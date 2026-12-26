;;; narya-pg-tests.el --- Tests for the Narya ProofGeneral mode  -*- lexical-binding: t -*-

;; Run by run-ert.sh, which sets NARYA_PG_DIR to the directory containing
;; narya.el and puts the narya executable being tested first on the PATH.
;;
;; Every test is skipped if ProofGeneral can't be found.  The tests that
;; start a narya process do everything in a temporary directory, and never
;; save the buffers they edit.

(require 'ert)
(require 'cl-lib)
(require 'subr-x)
(require 'seq)

;;; Loading ProofGeneral and the Narya mode

(setq proof-splash-enable nil
      create-lockfiles nil
      make-backup-files nil
      auto-save-default nil)

(defvar narya-pg-test-have-pg
  (or (require 'proof-site nil t)
      ;; ProofGeneral installed from ELPA/MELPA isn't on the load-path until
      ;; the package system is initialized.
      (progn
        (package-initialize)
        (require 'proof-site nil t)))
  "Non-nil if ProofGeneral could be loaded.")

;; Load the Narya mode from NARYA_PG_DIR explicitly, so that we test those
;; files and not any copy (or symlink) installed in ProofGeneral's own "narya"
;; subdirectory.  Errors here are not caught: if ProofGeneral is present but
;; the Narya mode fails to load, that should be a failure, not a skip.
(when narya-pg-test-have-pg
  (let ((dir (or (getenv "NARYA_PG_DIR")
                 (error "NARYA_PG_DIR is not set"))))
    (unless (assq 'narya proof-assistant-table)
      (push '(narya "Narya" "ny" nil (".nyo")) proof-assistant-table))
    (proof-ready-for-assistant 'narya)
    (push dir load-path)
    (load (expand-file-name "narya-syntax.el" dir) nil t)
    (load (expand-file-name "narya.el" dir) nil t)))

(defmacro narya-pg-test-with-buffer (contents &rest body)
  "Run BODY in a `narya-mode' buffer visiting a new temporary file with CONTENTS.
Afterwards, kill the narya process if there is one, and delete the file."
  (declare (indent 1))
  `(progn
     (skip-unless narya-pg-test-have-pg)
     (let* ((dir (make-temp-file "narya-pg-test" t))
            (file (expand-file-name "test.ny" dir)))
       (unwind-protect
           (progn
             (with-temp-file file (insert ,contents))
             (with-current-buffer (find-file-noselect file)
               (unwind-protect
                   (progn
                     (unless (derived-mode-p 'narya-mode) (narya-mode))
                     ,@body)
                 (when (proof-shell-live-buffer) (proof-shell-exit t))
                 (set-buffer-modified-p nil)
                 (kill-buffer))))
         (delete-directory dir t)))))

;;; Splitting a buffer into commands (no narya process)

(defun narya-pg-test-segments ()
  "Split the current buffer into spans as ProofGeneral would.
Return a list of (cmd TEXT) and (comment) elements, in buffer order."
  (mapcar (lambda (seg)
            (if (eq (car seg) 'cmd) (list 'cmd (nth 1 seg)) (list (car seg))))
          (reverse (proof-segment-up-to-parser (point-max)))))

(ert-deftest narya-pg-segments-keywords-in-comments ()
  "Command keywords inside comments don't start new commands."
  (narya-pg-test-with-buffer
      "axiom A : Type

{` Here we def ine the identity; see the end. `}
def f : A → A ≔ x ↦ x

{` Mutual with g; nothing to say about it, def, end. `}

and g : A → A ≔ x ↦ x

` a line comment mentioning def and end
axiom a : A
"
    (should
     (equal (narya-pg-test-segments)
            '((cmd "axiom A : Type")
              (comment)
              (cmd "def f : A → A ≔ x ↦ x

{` Mutual with g; nothing to say about it, def, end. `}

and g : A → A ≔ x ↦ x")
              (comment)
              (cmd "axiom a : A"))))))

(ert-deftest narya-pg-segments-about ()
  "An \"about\" command is a command of its own."
  (narya-pg-test-with-buffer "axiom A : Type\n\nabout A\n\naxiom a : A\n"
    (should (equal (narya-pg-test-segments)
                   '((cmd "axiom A : Type") (cmd "about A") (cmd "axiom a : A"))))))

;;; Classifying commands (no narya process)

(ert-deftest narya-pg-ignore-for-undo-count ()
  "Only commands that start with a query keyword are left out of undo counts."
  (narya-pg-test-with-buffer ""
    (dolist (cmd '("echo a" "synth a" "about f" "\n  echo a" "option parametric ≔ 1"))
      (should (proof-stringfn-match proof-ignore-for-undo-count cmd)))
    (dolist (cmd '("def f : A ≔ {` I thought about it `} a"
                   "def echoes : A ≔ a"
                   "axiom undone : A"
                   "def f : A ≔ a\n\nand g : B ≔ synth"))
      (should-not (proof-stringfn-match proof-ignore-for-undo-count cmd)))))

(ert-deftest narya-pg-state-preserving ()
  "Only commands that start with a query keyword are state-preserving."
  (narya-pg-test-with-buffer ""
    (dolist (cmd '("echo a" "synth a" "about f" "show holes" "display chars"))
      (should (funcall proof-state-preserving-p cmd)))
    (dolist (cmd '("def f : A ≔ {` show me `} a" "undo 1" "def shown : A ≔ a"))
      (should-not (funcall proof-state-preserving-p cmd)))))

;;; Processing and retracting with a real narya process

(defvar narya-pg-test-sent nil
  "The commands sent to narya so far, most recent first.")

(defun narya-pg-test-record-sent (strings &rest _)
  "Record STRINGS, the argument of `proof-shell-insert', in `narya-pg-test-sent'."
  (let ((str (if (listp strings) (apply #'concat strings) strings)))
    (push (string-trim str "[ \t\n\f]+" "[ \t\n\f]+") narya-pg-test-sent)))

(advice-add 'proof-shell-insert :before #'narya-pg-test-record-sent)

(defun narya-pg-test-take-sent ()
  "Return the commands sent to narya since the last call, in order.
Omit the \"chdir\" commands that ProofGeneral sends on its own."
  (prog1 (seq-remove (lambda (s) (string-prefix-p "chdir " s))
                     (reverse narya-pg-test-sent))
    (setq narya-pg-test-sent nil)))

(defun narya-pg-test-wait ()
  "Wait until narya has finished processing everything queued."
  (let ((deadline (+ (float-time) 120)))
    (while (or proof-shell-busy proof-action-list)
      (when (> (float-time) deadline)
        (error "Timed out waiting for narya"))
      (accept-process-output nil 0.1))))

(defun narya-pg-test-response ()
  "Return the contents of the response buffer."
  (with-current-buffer proof-response-buffer
    (buffer-substring-no-properties (point-min) (point-max))))

(defun narya-pg-test-goals ()
  "Return the contents of the goals buffer."
  (with-current-buffer proof-goals-buffer
    (buffer-substring-no-properties (point-min) (point-max))))

(defun narya-pg-test-process ()
  "Process the whole buffer and wait for it to finish."
  (setq narya-pg-test-sent nil)
  (proof-process-buffer)
  (narya-pg-test-wait))

(defun narya-pg-test-retract-to (str)
  "Retract to the beginning of the line containing the first occurrence of STR.
If STR is nil, retract the whole buffer."
  (setq narya-pg-test-sent nil)
  (goto-char (point-min))
  (when str
    (search-forward str)
    (beginning-of-line))
  (proof-retract-until-point)
  (narya-pg-test-wait))

(ert-deftest narya-pg-undo-counts ()
  "Retracting sends the right number of undos.
Commands with keywords in comments must count as one command each, and
\"about\" commands mustn't be counted."
  (narya-pg-test-with-buffer
      "axiom A : Type

def f : A → A ≔ x ↦ x

{` Mutual with g; nothing to say about it, def, end. `}

and g : A → A ≔ x ↦ x

about A

axiom a : A
"
    (narya-pg-test-process)
    (should (equal (narya-pg-test-take-sent)
                   '("axiom A : Type"
                     "def f : A → A ≔ x ↦ x

{` Mutual with g; nothing to say about it, def, end. `}

and g : A → A ≔ x ↦ x"
                     "about A"
                     "axiom a : A")))
    (should (string-match-p "axiom a assumed" (narya-pg-test-response)))
    (narya-pg-test-retract-to "about A")
    (should (equal (narya-pg-test-take-sent) '("undo 1")))
    (narya-pg-test-retract-to nil)
    (should (equal (narya-pg-test-take-sent) '("undo 2")))))

(ert-deftest narya-pg-undo-removes-holes ()
  "Retracting and reprocessing a mutual definition with a hole leaves one hole.
This used to leave two, because the word \"about\" in a comment made
ProofGeneral think the definition was a query command that needed no undo."
  (narya-pg-test-with-buffer
      "axiom A : Type

axiom a : A

def f : A ≔ ?

{` Nothing to say about g. `}

and g : A ≔ a
"
    (narya-pg-test-process)
    (should (string-match-p "there is 1 open hole" (narya-pg-test-response)))
    (narya-pg-test-retract-to "def f")
    (should (equal (narya-pg-test-take-sent) '("undo 1")))
    (narya-pg-test-process)
    (let ((response (narya-pg-test-response)))
      (should-not (string-match-p "redefining" response))
      (should (string-match-p "there is 1 open hole" response)))))

(defconst narya-pg-test-options-buffer
  "option parametric p (rel, Br) ≔ 2
` The mode theory
and modal ≔ spatial

axiom A : Type

axiom a : A
"
  "A buffer that begins with an \"option\" command.")

(ert-deftest narya-pg-segments-options ()
  "An \"option\" command with several settings is a single command."
  (narya-pg-test-with-buffer narya-pg-test-options-buffer
    (should (equal (narya-pg-test-segments)
                   '((cmd "option parametric p (rel, Br) ≔ 2
` The mode theory
and modal ≔ spatial")
                     (cmd "axiom A : Type")
                     (cmd "axiom a : A"))))))

(defmacro narya-pg-test-answering (answer &rest body)
  "Run BODY, answering ANSWER to any `y-or-n-p' question, and return the questions asked."
  (declare (indent 1))
  `(let ((questions nil))
     (cl-letf (((symbol-function 'y-or-n-p)
                (lambda (prompt) (push prompt questions) ,answer)))
       ,@body)
     questions))

(ert-deftest narya-pg-options ()
  "A buffer can begin with an \"option\" command.
ProofGeneral sends a \"chdir\" before them, which mustn't fix the type
theory.  Later commands can be retracted and reprocessed as usual."
  (narya-pg-test-with-buffer narya-pg-test-options-buffer
    (narya-pg-test-process)
    (should (string-match-p "axiom a assumed" (narya-pg-test-response)))
    (should (equal (narya-pg-test-take-sent)
                   '("option parametric p (rel, Br) ≔ 2
` The mode theory
and modal ≔ spatial"
                     "axiom A : Type"
                     "axiom a : A")))
    (narya-pg-test-retract-to "axiom A")
    (should (equal (narya-pg-test-take-sent) '("undo 2")))
    (narya-pg-test-process)
    (should (string-match-p "axiom a assumed" (narya-pg-test-response)))))

(ert-deftest narya-pg-options-retract-refused ()
  "Retracting the \"option\" command asks to restart Narya, and if not does nothing."
  (narya-pg-test-with-buffer narya-pg-test-options-buffer
    (narya-pg-test-process)
    (let ((end (proof-unprocessed-begin)))
      ;; Retracting them explicitly.
      (should (narya-pg-test-answering nil
                (should-error (narya-pg-test-retract-to nil) :type 'user-error)))
      (should (equal (narya-pg-test-take-sent) nil))
      (should (= (proof-unprocessed-begin) end))
      ;; Editing them.
      (goto-char (point-min))
      (search-forward "spa")
      (should (narya-pg-test-answering nil
                (should-error (insert "x"))))
      (should (string-match-p "≔ spatial\n" (buffer-string)))
      (should (= (proof-unprocessed-begin) end))
      (should (proof-shell-live-buffer)))))

(ert-deftest narya-pg-options-retract-restarts ()
  "Agreeing to restart Narya when retracting the \"option\" command kills it.
Then the buffer can be processed again with different options."
  (narya-pg-test-with-buffer narya-pg-test-options-buffer
    ;; Process all of the buffer the first time, and part of it the second.
    ;; In the latter case killing Narya retracts the buffer (since
    ;; `proof-no-fully-processed-buffer' is set), which mustn't ask again.
    (narya-pg-test-process)
    (dolist (partial '(nil t))
      (when partial (narya-pg-test-retract-to "axiom a"))
      (should (equal (narya-pg-test-answering t
                       (narya-pg-test-retract-to nil))
                     '("Retracting \"option\" commands requires restarting Narya.  Restart it? ")))
      (should-not (proof-shell-live-buffer))
      (should (proof-locked-region-empty-p))
      (goto-char (point-min))
      (search-forward (if partial "cospatial" "spatial"))
      (replace-match (if partial "spatial" "cospatial"))
      (narya-pg-test-process)
      (should (string-match-p "axiom a assumed" (narya-pg-test-response))))))

(defun narya-pg-test-settle ()
  "Give the timers started by Narya's output, such as a question, a chance to run."
  (dotimes (_ 5) (accept-process-output nil 0.05)))

(defconst narya-pg-test-plain-buffer "axiom A : Type\n\naxiom a : A\n"
  "A buffer that doesn't begin with an \"option\" command.")

(defconst narya-pg-test-restart-question
  "The type theory can only be changed by restarting Narya.  Restart it? "
  "The question asked when an \"option\" command needs Narya restarted.")

(ert-deftest narya-pg-options-after-retracting-all ()
  "An \"option\" command can be added at the top of a fully retracted buffer.
The retracted commands fixed the default type theory, which an \"option\"
command for it agrees with, so it is accepted without restarting Narya.
A second \"option\" command after it isn't, and restarting wouldn't help."
  (narya-pg-test-with-buffer narya-pg-test-plain-buffer
    (narya-pg-test-process)
    (narya-pg-test-retract-to nil)
    (goto-char (point-min))
    (insert "option modal ≔ trivial\n\n")
    (should (equal (narya-pg-test-answering t
                     (narya-pg-test-process)
                     (narya-pg-test-settle))
                   nil))
    (should (string-match-p "axiom a assumed" (narya-pg-test-response)))
    (should (equal (narya-pg-test-answering t (narya-pg-test-retract-to nil))
                   '("Retracting \"option\" commands requires restarting Narya.  Restart it? ")))
    (goto-char (point-min))
    (insert "option modal ≔ spatial\n\n")
    (should (equal (narya-pg-test-answering t
                     (narya-pg-test-process)
                     (narya-pg-test-settle))
                   nil))
    (should (string-match-p "E2323" (narya-pg-test-response)))
    (should (proof-shell-live-buffer))))

(ert-deftest narya-pg-options-after-retracting-all-restarts ()
  "An \"option\" command at the top of a fully retracted buffer offers a restart.
That happens if it disagrees with the type theory fixed by the retracted
commands.  After the restart the buffer can be processed."
  (narya-pg-test-with-buffer narya-pg-test-plain-buffer
    (narya-pg-test-process)
    (narya-pg-test-retract-to nil)
    (goto-char (point-min))
    (insert "option parametric p ≔ 2\n\n")
    (should (equal (narya-pg-test-answering t
                     (narya-pg-test-process)
                     (narya-pg-test-settle))
                   (list narya-pg-test-restart-question)))
    (should-not (proof-shell-live-buffer))
    (should (proof-locked-region-empty-p))
    (should (equal (narya-pg-test-answering t
                     (narya-pg-test-process)
                     (narya-pg-test-settle))
                   nil))
    (should (string-match-p "axiom a assumed" (narya-pg-test-response)))))

(ert-deftest narya-pg-options-after-query ()
  "An \"option\" command after a query doesn't offer to restart Narya.
ProofGeneral doesn't tell Narya when it retracts a query, so the query may
still precede the \"option\" command, and then restarting wouldn't help:
the \"option\" command has to be moved."
  (narya-pg-test-with-buffer "echo Type\n\noption parametric p ≔ 2\n\naxiom A : Type\n"
    (should (equal (narya-pg-test-answering t
                     (narya-pg-test-process)
                     (narya-pg-test-settle))
                   nil))
    (should (string-match-p "E2323" (narya-pg-test-response)))
    (should (proof-shell-live-buffer))))

(ert-deftest narya-pg-options-before-query ()
  "A query processes the \"option\" command first, so that it fixes the type theory."
  (narya-pg-test-with-buffer narya-pg-test-options-buffer
    (narya-process-option-block)
    (narya-pg-test-wait)
    (should (= (proof-unprocessed-begin)
               (save-excursion (goto-char (point-min))
                               (search-forward "spatial")
                               (point))))
    (proof-shell-invisible-command "echo Type⁽ᵖ⁾" t)
    (should (string-match-p "Type⁽ᵖ⁾" (narya-pg-test-response)))
    ;; Exiting Narya retracts the partly processed buffer, including the
    ;; "option" command, without asking.
    (should (equal (narya-pg-test-answering t (proof-shell-exit t)) nil))
    (should (proof-locked-region-empty-p))))

(ert-deftest narya-pg-switch-buffer-restarts ()
  "Activating scripting in another buffer restarts Narya without asking.
So each buffer can have its own options, or its own arguments for Narya,
including the first buffer when it's activated again."
  (narya-pg-test-with-buffer narya-pg-test-options-buffer
    (let* ((first (current-buffer))
           (plain "axiom A : Type\n\naxiom a : A\n")
           (others
            (mapcar
             (lambda (file+contents)
               (let ((file (expand-file-name (car file+contents))))
                 (with-temp-file file (insert (cdr file+contents)))
                 ;; As in `narya-pg-test-with-buffer', since ProofGeneral
                 ;; may not associate ".ny" files with Narya by itself.
                 (with-current-buffer (find-file-noselect file)
                   (unless (derived-mode-p 'narya-mode) (narya-mode))
                   (current-buffer))))
             `(("cospatial.ny" . ,(replace-regexp-in-string
                                   "spatial" "cospatial" narya-pg-test-options-buffer))
               ("plain.ny" . ,plain))))
           ;; Don't ask to save the buffers, which the tests never do.
           (proof-query-file-save-when-activating-scripting nil)
           (proc nil))
      (unwind-protect
          (progn
            (with-current-buffer (nth 1 others)
              (setq-local narya-prog-args narya-pg-test-deprecated-args))
            ;; The plain buffer is left partly processed, the others fully.
            (dolist (buf (append (list first) others (list first)))
              (with-current-buffer buf
                (should (equal (narya-pg-test-answering t (narya-pg-test-process)) nil))
                (should (eq proof-script-buffer buf))
                (should-not (eq proc (get-buffer-process proof-shell-buffer)))
                (setq proc (get-buffer-process proof-shell-buffer))
                (dolist (other (append (list first) others))
                  (unless (eq other buf)
                    (should (with-current-buffer other (proof-locked-region-empty-p)))))
                (let ((response (narya-pg-test-response)))
                  (should (eq (and (string-match-p "E0101" response) t)
                              (eq buf (nth 1 others))))
                  (should (string-match-p "axiom a assumed" response)))
                (when (eq buf (nth 1 others))
                  (narya-pg-test-retract-to "axiom a")))))
        (dolist (buf others)
          (with-current-buffer buf
            (set-buffer-modified-p nil)
            (kill-buffer)))))))

(ert-deftest narya-pg-stale-prog-args ()
  "Starting scripting offers to reset `narya-prog-args' if the -*- line changed.
If the offer is declined, it isn't made again for the same values."
  (let ((enable-local-variables :all)
        (spec "-*- narya-prog-args: (\"-proofgeneral\" \"-arity\" \"2\") -*-"))
    (narya-pg-test-with-buffer (concat "{` " spec " `}\naxiom A : Type\n")
      (let ((edit (lambda (from to)
                    (goto-char (point-min))
                    (search-forward from)
                    (replace-match to t t)
                    (when (proof-shell-live-buffer) (proof-shell-exit t))))
            (deprecated (lambda () (and (string-match-p "E0101" (narya-pg-test-response)) t))))
        (should (equal narya-prog-args narya-pg-test-deprecated-args))
        ;; Unchanged.
        (should (equal (narya-pg-test-answering t (narya-pg-test-process)) nil))
        (should (funcall deprecated))
        ;; Removed, and reset to the global value.
        (funcall edit spec "")
        (should (equal (narya-pg-test-answering t (narya-pg-test-process))
                       '("Local variables no longer set `narya-prog-args'; reset it from (\"-proofgeneral\" \"-arity\" \"2\") to (\"-proofgeneral\")? ")))
        (should-not (local-variable-p 'narya-prog-args))
        (should-not (funcall deprecated))
        ;; Added again, and reset.
        (funcall edit "{` " (concat "{` " spec))
        (should (equal (narya-pg-test-answering t (narya-pg-test-process))
                       '("The file's local variables set `narya-prog-args' to (\"-proofgeneral\" \"-arity\" \"2\"), but it is (\"-proofgeneral\").  Reset it? ")))
        (should (equal narya-prog-args narya-pg-test-deprecated-args))
        (should (funcall deprecated))
        ;; Changed, and not reset, which isn't asked again.
        (funcall edit "\"2\")" "\"1\")")
        (should (= (length (narya-pg-test-answering nil (narya-pg-test-process))) 1))
        (should (equal narya-prog-args narya-pg-test-deprecated-args))
        (proof-shell-exit t)
        (should (equal (narya-pg-test-answering nil (narya-pg-test-process)) nil))
        (should (equal narya-prog-args narya-pg-test-deprecated-args))))))

(ert-deftest narya-pg-adds-proofgeneral-flag ()
  "Narya is started with \"-proofgeneral\" even if `narya-prog-args' lacks it.
The variable itself isn't changed."
  (narya-pg-test-with-buffer "axiom A : Type\n\naxiom a : A\n"
    (setq-local narya-prog-args '("-arity" "2"))
    (narya-pg-test-process)
    (should (equal (cdr (process-command (get-buffer-process proof-shell-buffer)))
                   '("-proofgeneral" "-arity" "2")))
    (should (equal narya-prog-args '("-arity" "2")))
    (should (string-match-p "axiom a assumed" (narya-pg-test-response)))))

;;; Messages issued before the first prompt

(defconst narya-pg-test-deprecated-args '("-proofgeneral" "-arity" "2")
  "Arguments for narya that make it warn about a deprecated flag on startup.")

(ert-deftest narya-pg-startup-warning ()
  "A warning issued before the first prompt is shown with the first response.
It isn't shown again after the next command."
  (narya-pg-test-with-buffer "axiom A : Type\n\naxiom a : A\n"
    (let ((narya-prog-args narya-pg-test-deprecated-args))
      (narya-pg-test-process)
      (let ((response (narya-pg-test-response)))
        (should (string-match-p "E0101" response))
        (should (string-match-p "axiom a assumed" response)))
      (proof-shell-invisible-command "echo A" t)
      (should-not (string-match-p "E0101" (narya-pg-test-response))))))

(ert-deftest narya-pg-startup-warning-query ()
  "A warning issued before the first prompt is shown with the response to a query."
  (narya-pg-test-with-buffer "axiom A : Type\n"
    (let ((narya-prog-args narya-pg-test-deprecated-args))
      (proof-shell-invisible-command "echo Type" t)
      (let ((response (narya-pg-test-response)))
        (should (string-match-p "E0101" response))
        (should (string-match-p "Type" response))))))

(ert-deftest narya-pg-startup-warning-comment ()
  "A warning issued before the first prompt is shown on processing only a comment.
Then it isn't shown again with the response to the next command."
  (narya-pg-test-with-buffer "{` A comment `}\n\naxiom A : Type\n"
    (let ((narya-prog-args narya-pg-test-deprecated-args))
      (goto-char (point-min))
      (search-forward "`}")
      (setq narya-pg-test-sent nil)
      (proof-assert-until-point)
      (narya-pg-test-wait)
      (should (equal (narya-pg-test-take-sent) nil))
      (should (string-match-p "E0101" (narya-pg-test-response)))
      (narya-pg-test-process)
      (should (equal (narya-pg-test-take-sent) '("axiom A : Type")))
      (let ((response (narya-pg-test-response)))
        (should-not (string-match-p "E0101" response))
        (should (string-match-p "axiom A assumed" response))))))

(ert-deftest narya-pg-startup-warning-toggle ()
  "A warning issued before the first prompt is shown on toggling scripting on.
Then it isn't shown again with the response to the next command."
  (narya-pg-test-with-buffer "axiom A : Type\n"
    (let ((narya-prog-args narya-pg-test-deprecated-args))
      (setq narya-pg-test-sent nil)
      (call-interactively #'proof-toggle-active-scripting)
      (narya-pg-test-wait)
      (should (eq proof-script-buffer (current-buffer)))
      (should (equal (narya-pg-test-take-sent) nil))
      (should (string-match-p "E0101" (narya-pg-test-response)))
      (narya-pg-test-process)
      (should (equal (narya-pg-test-take-sent) '("axiom A : Type")))
      (let ((response (narya-pg-test-response)))
        (should-not (string-match-p "E0101" response))
        (should (string-match-p "axiom A assumed" response))))))

(ert-deftest narya-pg-no-startup-output ()
  "Without anything printed before the first prompt, responses are unchanged."
  (narya-pg-test-with-buffer "axiom A : Type\n\naxiom a : A\n"
    (narya-pg-test-process)
    (should-not narya-startup-output)
    (should (string-prefix-p " ￫ info[I0001]\n ￮ axiom a assumed"
                             (narya-pg-test-response)))))

;;; Solving holes

(defun narya-pg-test-solve (term)
  "Solve the first hole in the buffer with TERM."
  (goto-char (1+ (caar (narya-pg-test-holes))))
  (narya-solve-hole-with (narya-get-hole-overlay (point)) term)
  (narya-pg-test-wait))

(defun narya-pg-test-holes ()
  "Return the (START . TEXT) of each hole overlay in the current buffer, in order."
  (sort (cl-loop for ovl in (overlays-in (point-min) (point-max))
                 when (overlay-get ovl 'narya-hole)
                 collect (cons (overlay-start ovl)
                               (buffer-substring-no-properties
                                (overlay-start ovl) (overlay-end ovl))))
        (lambda (x y) (< (car x) (car y)))))

(ert-deftest narya-pg-hole-delimiters-in-comments ()
  "Hole delimiters inside comments and strings aren't mistaken for holes."
  (dolist (reformat '(nil t))
    (dolist (comment '("{`foo ¿ʔ `}"
                       "{` unbalanced ¿ `}"
                       "{` unbalanced ʔ `}"
                       "{` labeled ⁇7¿ʔ `}"
                       "{` nested {` ¿ `} ⁇7¿ʔ `}"
                       "` line ⁇7¿ʔ ¿"))
      (ert-info ((format "reformat %s, comment %S" reformat comment))
        (narya-pg-test-with-buffer
            (concat "def test : Type ≔ codata [\n" comment "\n| x .fst : ?\n"
                    comment "\n| x .snd : ¿ ` ⁇ {` ʔ\n" comment "\n]\n\n"
                    "axiom A : Type\n")
          (let ((narya-reformat-commands reformat))
            (narya-pg-test-process)
            (should (equal (mapcar #'cdr (narya-pg-test-holes))
                           '("¿ʔ" "¿ ` ⁇ {` ʔ")))
            ;; The comments are unchanged, and everything was processed.
            (should (= (how-many (regexp-quote comment) (point-min) (point-max)) 3))
            (should (= (proof-unprocessed-begin)
                       (save-excursion
                         (goto-char (point-max))
                         (skip-chars-backward " \t\n")
                         (point))))
            ;; Reformatting explicitly also preserves the holes.
            (goto-char (caar (narya-pg-test-holes)))
            (narya-reformat-command)
            (narya-pg-test-wait)
            (should (equal (mapcar #'cdr (narya-pg-test-holes))
                           '("¿ʔ" "¿ ` ⁇ {` ʔ")))
            (should (= (how-many (regexp-quote comment) (point-min) (point-max))
                       3))))))))

(ert-deftest narya-pg-solvable-hole-contents ()
  "The contents of a hole don't affect how the rest of the buffer is split."
  (dolist (reformat '(nil t))
    (dolist (hole '("¿ {` ʔ" "¿ \" ʔ" "¿ ( ] ʔ" "¿ a\ndef b ʔ"))
      (ert-info ((format "reformat %s, hole %S" reformat hole))
        (narya-pg-test-with-buffer
            (concat "axiom A : Type\n\ndef x : A ≔ " hole
                    "\n\n{` def `}\n\ndef y : A ≔ ?\n")
          (let ((narya-reformat-commands reformat))
            (narya-pg-test-process)
            (should-not (string-match-p "error\\|anomaly" (narya-pg-test-response)))
            (should (= (length (narya-pg-test-holes)) 2))
            (should (equal (cdr (cadr (narya-pg-test-holes))) "¿ʔ"))))))))

(ert-deftest narya-pg-hole-syntax-after-edits ()
  "The syntax of holes stays correct when the buffer is edited.
After each edit, it is the same as if computed from scratch."
  (cl-labels
      ((states ()
         (let (res)
           (syntax-propertize (point-max))
           (dotimes (i (1+ (buffer-size)))
             (let ((s (save-excursion (syntax-ppss (+ (point-min) i)))))
               (push (list (nth 3 s) (nth 4 s) (nth 9 s)) res)))
           (nreverse res)))
       (check ()
         (let ((incremental (states))
               (text (buffer-substring-no-properties (point-min) (point-max))))
           (should (equal incremental
                          (with-temp-buffer
                            (insert text)
                            (delay-mode-hooks (narya-mode))
                            (narya-mode-extra-config)
                            (states))))))
       (edit (from to)
         (goto-char (point-min))
         (search-forward from)
         (replace-match to t t)
         (check))
       (comment-p (str)
         (goto-char (point-min))
         (search-forward str)
         (and (nth 4 (save-excursion (syntax-ppss (1- (point))))) t)))
    (narya-pg-test-with-buffer
        (concat "def x : A ≔ ¿ one\n {` two\n (three [ ʔ\n"
                (make-string 1500 ?z) "\n{` four `}\ndef y : A ≔ ¿ five ʔ\n")
      (check)
      (should-not (comment-p "two"))
      (should (comment-p "four"))
      (should (narya-in-hole-p (progn (goto-char (point-min)) (search-forward "two"))))
      ;; Deleting and restoring delimiters
      (edit "¿ one" "one")
      (should (comment-p "two"))
      (edit "one" "¿ one")
      (should-not (comment-p "two"))
      (edit "[ ʔ" "[")
      (should (comment-p "two"))
      (edit "[" "[ ʔ")
      (should-not (comment-p "two"))
      (should (comment-p "four"))
      ;; Closing a hole far away
      (edit "[ ʔ" "[")
      (edit "`}\n" "`} ʔ\n")
      (should-not (comment-p "four"))
      (edit "`} ʔ" "`}")
      (edit "[" "[ ʔ")
      ;; Matched parentheses and nested holes
      (edit "(three [" "(three) ¿ ` ʔ")
      (goto-char (point-min))
      (search-forward "(three")
      (should (= (scan-sexps (- (point) 6) 1) (1+ (point))))
      ;; Commenting out a hole
      (edit "def x" "{` def x")
      (edit "ʔ\nz" "ʔ `} `}\nz")
      (should (comment-p "one")))))

(ert-deftest narya-pg-unclosed-hole ()
  "An unclosed hole doesn't swallow the commands after it."
  (narya-pg-test-with-buffer
      "axiom A : Type\n\ndef x : A ≔ ¿ {` a `}\n\ndef y : A ≔ ?\n"
    (goto-char (point-min))
    (search-forward "def x")
    (goto-char (match-beginning 0))
    (should (eq (narya-parse-cmdstart) 'cmd))
    (should (looking-back "¿" (point-min)))
    ;; If the hole is closed further on, the new command is found at once,
    ;; even though nothing has yet asked for the syntax after the change.
    (syntax-ppss (point-max))
    (goto-char (point-max))
    (insert "ʔ")
    (goto-char (point-min))
    (search-forward "def x")
    (goto-char (match-beginning 0))
    (should (eq (narya-parse-cmdstart) 'cmd))
    (should (= (point) (point-max)))))

(ert-deftest narya-pg-fontify-hole-delimiters-in-comments ()
  "Hole delimiters inside comments are fontified as part of the comment."
  (narya-pg-test-with-buffer
      "{` a ¿ b ! c ʔ d ! e `}\ndef x : A ≔ ¿ f ! g ʔ\n"
    (font-lock-ensure)
    (cl-flet ((face-of (str)
                (goto-char (point-min))
                (search-forward str)
                (get-text-property (1- (point)) 'face)))
      (dolist (str '("¿" "b" "!" "c" "ʔ" "d" "e"))
        (should (eq (face-of str) 'font-lock-comment-face)))
      (dolist (str '("≔ ¿" "f !" "g ʔ"))
        (should (eq (face-of str) 'font-lock-warning-face))))))

(ert-deftest narya-pg-query-holes ()
  "The holes in an \"echo\" or \"synth\" command don't become solvable holes.
They are discarded when the command finishes, but their goals are shown."
  (dolist (reformat '(nil t))
    (dolist (query '("synth f ?" "echo f ?" "synth f ¿ a ʔ"
                     "echo f ¿ ⁇7¿ʔ ʔ"
                     "echo f ¿ {` \" ʔ" "echo f ¿ `} \" ¿ ` ʔ ʔ"
                     "echo f ¿ ( {` ] ʔ" "echo f ¿ a\ndef ( ʔ"))
      (ert-info ((format "reformat %s, query %S" reformat query))
        (narya-pg-test-with-buffer
            (concat "axiom A : Type\n\naxiom f : A → A\n\n" query
                    "\n\ndef x : A ≔ ?\n")
          (let ((narya-reformat-commands reformat))
            (narya-pg-test-process)
            (should-not (string-match-p "error\\|anomaly" (narya-pg-test-response)))
            (should (equal (mapcar #'cdr (narya-pg-test-holes)) '("¿ʔ")))
            (should (string-search
                     query
                     (buffer-substring-no-properties (point-min) (point-max))))))))))

(ert-deftest narya-pg-solve-without-reformatting ()
  "Solving a hole without reformatting puts the new holes in the right places.
The user's term is inserted verbatim, including any comments and
whitespace before it, and in parentheses if necessary."
  (dolist (reformat '(nil t))
    (dolist (term '("f ?"
                    "  f ?"
                    "{` lead `} f ?"
                    "{` ≔ long unicode → comment `} f ?"
                    "` lead\nf ?"
                    "\n  ` lead\n\n  f ?"))
      (dolist (def '("def x : A ≔ ?\n" "def x : A ≔ f ?\n"))
        (ert-info ((format "reformat %s, solving %S with %S" reformat def term))
          (narya-pg-test-with-buffer
              (concat "axiom A : Type\n\naxiom f : A → A\n\n" def "\naxiom b : A\n")
            (let ((narya-reformat-commands reformat))
              (narya-pg-test-process)
              (should (= (length (narya-pg-test-holes)) 1))
              (narya-pg-test-solve term)
              (let ((holes (narya-pg-test-holes)))
                (should (equal (mapcar #'cdr holes) '("¿ʔ")))
                ;; Point is inside the new hole.
                (should (= (point) (1+ (caar holes)))))
              (unless reformat
                (should (string-search
                         (string-replace "?" "¿ʔ" term)
                         (buffer-substring-no-properties (point-min) (point-max))))))))))))

(ert-deftest narya-pg-solve-ending-in-line-comment ()
  "A line comment ending a solving term doesn't comment out what follows the hole."
  (dolist (reformat '(nil t))
    (dolist (term '("f a ` after" "f a {` block `} ` after" "f a {` after `}"))
      (dolist (def '("def x : A ≔ ?\n"
                     "def x : A ≔ f ?\n"
                     "def x : A ≔ (?)\n"
                     "def x : A ≔ g ? a\n"
                     "def x : A ≔ f (f ?)\n"))
        (ert-info ((format "reformat %s, solving %S with %S" reformat def term))
          (narya-pg-test-with-buffer
              (concat "axiom A : Type\n\naxiom f : A → A\n\naxiom g : A → A → A\n\naxiom a : A\n\n"
                      def "\naxiom b : A\n")
            (let ((narya-reformat-commands reformat))
              (narya-pg-test-process)
              (narya-pg-test-solve term)
              (should-not (narya-pg-test-holes))
              (goto-char (point-min))
              (should (search-forward "after" nil t))
              ;; The resulting buffer is still valid, with the same commands.
              (narya-pg-test-retract-to nil)
              (narya-pg-test-process)
              (should (= (length (narya-pg-test-take-sent)) 6))
              (should-not (eq proof-shell-last-output-kind 'error))
              (should (string-match-p "axiom b assumed" (narya-pg-test-response))))))))))

(ert-deftest narya-pg-solve-no-unnecessary-newline ()
  "A newline is only added after a line comment if something follows the hole."
  (dolist (case '(("?" "f a ` after" "f a ` after")
                  ("(?)" "a ` after" "(a ` after\n             )")
                  ("(?)" "a {` after `}" "(a {` after `})")
                  ("f ?" "f a ` after" "f (f a ` after\n              )")))
    (narya-pg-test-with-buffer
        (format "axiom A : Type\n\naxiom f : A → A\n\naxiom a : A\n\ndef x : A ≔ %s\n\naxiom b : A\n"
                (nth 0 case))
      (let ((narya-reformat-commands nil))
        (narya-pg-test-process)
        (narya-pg-test-solve (nth 1 case))
        (goto-char (point-min))
        (search-forward "def x : A ≔ ")
        (should (equal (buffer-substring-no-properties
                        (point) (progn (search-forward "\n\naxiom b") (match-beginning 0)))
                       (nth 2 case)))))))

(ert-deftest narya-pg-solve-keeps-response ()
  "The hints and goals of solving a hole aren't replaced by those of reformatting it."
  (dolist (reformat '(nil t))
    (ert-info ((format "reformat %s" reformat))
      (narya-pg-test-with-buffer
          "axiom F : Type → Type\n\ndef X : Type ≔ F ?\n\naxiom b : Type\n"
        (let ((narya-reformat-commands reformat))
          (narya-pg-test-process)
          (narya-pg-test-solve "sig (fst : ?)")
          (should (equal (mapcar #'cdr (narya-pg-test-holes)) '("¿ʔ")))
          (should (string-match-p "H0403" (narya-pg-test-response)))
          (should (string-match-p "hole \\?[0-9]+:" (narya-pg-test-goals))))))))

(ert-deftest narya-pg-parenthesize-line-comments ()
  "Parenthesizing a term doesn't comment out the closing parenthesis."
  (narya-pg-test-with-buffer ""
    (should (equal (narya-parenthesize-term "f a") "(f a)"))
    (should (equal (narya-parenthesize-term "f a ` c") "(f a ` c\n)"))
    (should (equal (narya-parenthesize-term "f a ` c {` d `}") "(f a ` c {` d `}\n)"))
    (should (equal (narya-parenthesize-term "f a {` c ` d `}") "(f a {` c ` d `})"))
    (should (equal (narya-parenthesize-term "f ` c\na") "(f ` c\na)"))))

(ert-deftest narya-pg-syntax-propertize-hole-past-end ()
  "A hole can extend past the end of the region being propertized.
This used to signal \"Invalid search bound (wrong side of point)\"."
  (narya-pg-test-with-buffer "def f : A ≔ ¿\n\"ʔ\n\ndef g : A ≔ ¿ʔ\n"
    (goto-char (point-min))
    (search-forward "¿")
    (narya-syntax-propertize (point-min) (point))
    ;; The whole of the first hole is still parsed correctly.
    (syntax-ppss-flush-cache (point-min))
    (goto-char (point-min))
    (search-forward "def g")
    (should-not (nth 3 (syntax-ppss)))
    (should-not (narya-in-hole-p))))

;;; narya-pg-tests.el ends here

;;; Highlighting errors

(defun narya-pg-test-highlighted ()
  "Return the highlighted parts of the buffer, as (START . TEXT), in order."
  (sort (mapcar (lambda (ovl)
                  (cons (overlay-start ovl)
                        (buffer-substring-no-properties
                         (overlay-start ovl) (overlay-end ovl))))
                (seq-filter #'overlay-buffer narya-error-overlays))
        (lambda (x y) (< (car x) (car y)))))

(ert-deftest narya-pg-highlight-error ()
  "An error in a command is highlighted where it occurs."
  (narya-pg-test-with-buffer
      "axiom A : Type\n\naxiom a : B\n\naxiom b : A\n"
    (narya-pg-test-process)
    (should (equal (narya-pg-test-highlighted) '((27 . "B"))))))

(ert-deftest narya-pg-highlight-import-error ()
  "Errors in an imported file highlight only the \"import\" command.
They used to highlight whatever was in the current buffer at the same
distance after that command as the error was from the start of its file."
  (narya-pg-test-with-buffer
      "axiom A : Type\n\nimport \"lib\"\n\naxiom b : A\n\naxiom c : A\n\naxiom d : A\n"
    (with-temp-file (expand-file-name "lib.ny" default-directory)
      (insert "axiom X : Type\n\naxiom x : Y\n\naxiom z : Z\n"))
    (narya-pg-test-process)
    (should (string-match-p "unbound variable: Y" (narya-pg-test-response)))
    (should (equal (narya-pg-test-highlighted) '((17 . "import \"lib\""))))))
