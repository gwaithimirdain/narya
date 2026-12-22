;;; narya.el --- Proof General instance for Narya  -*- lexical-binding: t -*-

;; URL: https://github.com/gwaithimirdain/narya
;; Version: 0.1
;; Package-Requires: ((emacs "29.1") (proof-general "4.5"))
;; Keywords: languages

;;; Commentary:

;; This is a Proof General mode for the proof assistant Narya.  It lives
;; outside the Proof General directory: rather than being listed in
;; `proof-assistant-table-default', it registers itself when loaded, and the
;; autoloads below make visiting a .ny file load it.

;;; Code:

;;;###autoload (autoload 'narya-mode "narya" "Major mode for Narya proof scripts." t)
;;;###autoload (add-to-list 'auto-mode-alist '("\\.ny\\'" . narya-mode))
;;;###autoload (add-to-list 'completion-ignored-extensions ".nyo")

(eval-and-compile
  (require 'proof-site)
  ;; Proof General's built-in instances are registered in
  ;; `proof-assistant-table-default'; since we aren't, add ourselves here.
  (add-to-list 'proof-assistant-table '(narya "Narya" "ny" nil (".nyo")))
  ;; This must precede loading `pg-custom', which defines the per-assistant
  ;; settings (like `narya-toolbar-entries') for the assistant configured here.
  (proof-ready-for-assistant 'narya "Narya")
  (require 'pg-custom)
  (require 'proof)
  (require 'proof-config)
  (require 'proof-easy-config))

(require 'narya-syntax)
(require 'font-lock)
(require 'ansi-color)

(defun narya-script-preprocess (_file _start _end cmd)
  "Add a formfeed at the end of a command, as a delimiter."
  (list (concat cmd "\n\x0C\n")))

(defvar narya-hole-overlays nil
  "List of overlays marking the locations of open holes")
  
(defun narya-delete-all-holes ()
  "Delete all hole overlays and reset `narya-hole-overlays' to nil."
  (mapc #'narya-delete-hole-overlay narya-hole-overlays)
  (setq narya-hole-overlays nil))

(add-hook 'proof-shell-kill-function-hooks #'narya-delete-all-holes)

(defcustom narya-reformat-commands t
  "Automatically reformat commands upon processing and solving holes."
  :type 'boolean
  :group 'narya)

(defvar narya-pending-hole-positions nil
  "Temporary storage for hole positions when executing commands invisibly.")

(defvar narya-pending-reformatted nil
  "Temporary storage for reformatted hole-filling term.")

(defvar narya-pending-parenthesized nil
  "Temporary storage for parenthesization of hole-filling term.")

(defun narya-create-hole-overlays (start-position relative-positions)
  "Create overlays for holes at START-POSITION plus RELATIVE-POSITIONS.
Each entry in RELATIVE-POSITIONS should be a list of the form
\(START-OFFSET END-OFFSET HOLE-ID), with offsets in bytes.
Also replaces single ? holes with ¿ʔ.
Return the number of such overlays created."
  (let ((positions
         (cl-map 'list
                 (lambda (pos)
                   (let ((start (set-marker (make-marker) (byte-to-position (+ start-position (nth 0 pos)))))
                         (end (set-marker (make-marker) (byte-to-position (+ start-position (nth 1 pos))))))
                     (set-marker-insertion-type start t)
                     (list start end (nth 2 pos))))
                 relative-positions))
        (count 0))
    (dolist (pos positions)
      (let ((start (nth 0 pos))
            (end (nth 1 pos))
            (hole-id (nth 2 pos)))
        (save-excursion
          (goto-char start)
          (when (looking-at "\\?")
            ;; We insert first and then delete, so that the inserted
            ;; text remains inside the processed region.
            (insert "¿ʔ")
            (delete-char 1)
            (set-marker start (- (point) 2))
            (set-marker end (point))))
        (narya-create-hole-overlay start end hole-id))
      (setq count (+ count 1)))
    count))

(defface narya-hole-delimiter-face
  '((t (:inherit font-lock-warning-face)))
  "Face used for the ¿, ʔ, and ! delimiters of a hole.
Applied with an overlay rather than by font-lock, since font-lock only
sets text properties, which are invisible underneath the overlay face of
Proof General's processed region."
  :group 'narya)

(defvar narya-hole-delimiter-priority 100
  "Priority of the overlays highlighting hole delimiters.
It must be greater than that of Proof General's locked-region overlay,
so that the delimiters remain visible inside the processed region.")

(defun narya-make-hole-delimiter-overlay (beg end)
  "Create an overlay highlighting a hole delimiter from BEG to END."
  (let ((ovl (make-overlay beg end nil
                           ;; Text typed next to a delimiter belongs to
                           ;; the hole contents, not to the delimiter.
                           t nil)))
    (overlay-put ovl 'narya-hole-delimiter t)
    (overlay-put ovl 'face 'narya-hole-delimiter-face)
    (overlay-put ovl 'priority narya-hole-delimiter-priority)
    ;; If the delimiter is deleted, so is its overlay.
    (overlay-put ovl 'evaporate t)
    ovl))

(defun narya-mark-hole-delimiters (ovl)
  "Create overlays highlighting the delimiters of the hole overlay OVL.
These are its opening ¿, its closing ʔ, and any ! that subdivides it at
top level (those subdividing a nested hole belong to that hole instead).
Any previously created such overlays are deleted first, so this can also
be used to update them after the contents of the hole have been edited."
  (mapc #'delete-overlay (overlay-get ovl 'narya-hole-delimiters))
  (overlay-put ovl 'narya-hole-delimiters nil)
  (let ((start (overlay-start ovl))
        (end (overlay-end ovl))
        (delimiters nil))
    (when (and start end (< start end))
      (save-excursion
        ;; The opening ¿.
        (push (narya-make-hole-delimiter-overlay start (1+ start)) delimiters)
        ;; The top-level !s.  Stopping short of the last character means
        ;; that the closing ʔ is not found, so the loop terminates there.
        (goto-char (1+ start))
        (let (data)
          (while (and (setq data (narya-next-hole-subdivision (1- end)))
                      (nth 0 data))
            (push (narya-make-hole-delimiter-overlay (nth 1 data) (nth 2 data))
                  delimiters)))
        ;; The closing ʔ.
        (push (narya-make-hole-delimiter-overlay (1- end) end) delimiters)))
    (overlay-put ovl 'narya-hole-delimiters delimiters)))

(defun narya-update-hole-delimiters (start end _length)
  "Update the delimiter overlays of any hole touched by an edit.
For `after-change-functions' in Narya-mode buffers."
  (dolist (ovl (overlays-in (max (point-min) (1- start))
                            (min (point-max) (1+ end))))
    (when (overlay-get ovl 'narya-hole)
      (narya-mark-hole-delimiters ovl))))

(defun narya-delete-hole-overlay (ovl)
  "Delete the hole overlay OVL, along with its delimiter overlays."
  (mapc #'delete-overlay (overlay-get ovl 'narya-hole-delimiters))
  (delete-overlay ovl))

(defun narya-create-hole-overlay (char-start char-end hole-id)
  "Create a single hole overlay.
The start and end regions should include the already-inserted ¿ and ʔ."
  (when (and char-start char-end)
    (let ((ovl (make-overlay char-start char-end nil
                             ;; No text should be inserted outside the
                             ;; hole anyway.
                             t nil)))
      (overlay-put ovl 'narya-hole hole-id)
      (overlay-put ovl 'face '(:extend t :inherit highlight))
      (narya-mark-hole-delimiters ovl)
      (push ovl narya-hole-overlays)
      ovl)))

(defun narya-skip-block-comment (limit)
  "Move past the end of the block comment that point is just inside of.
Block comments can be nested.  If the comment doesn't end before LIMIT,
move to LIMIT."
  (let ((nesting 1))
    (while (and (> nesting 0)
                (re-search-forward "{`\\|`}" limit 'limit))
      (setq nesting (if (eq (char-before) ?`) (1+ nesting) (1- nesting))))))

(defun narya-create-marked-hole-overlays (start end)
  "Create hole overlays from markers of the form ⁇0¿...ʔ from START to END.
Hole delimiters inside comments and strings are ignored.  So are holes
without a number: they belong to a command like \"echo\" that discards its
holes when it finishes, so they can't be solved.  END should be a marker,
since the hole numbers are deleted.
Return the number of such overlays created."
  (goto-char start)
  (let ((count 0) data)
    ;; We find comments and strings ourselves, as the Narya lexer does,
    ;; rather than with `syntax-ppss', since the latter would also
    ;; recognize them inside of holes, where Narya doesn't.
    (while (re-search-forward "{`\\|[`\"]\\|\\(?:⁇\\([[:digit:]]+\\)\\)?¿" end 'limit)
      (cond
       ((match-beginning 1)             ; A numbered hole
        (let ((number (string-to-number (match-string 1)))
              (hole-start (copy-marker (1- (point)))))
          (delete-region (match-beginning 0) hole-start)
          (goto-char (1+ hole-start))
          ;; Skip over the subdivisions to find the end of the hole.
          (while (and (setq data (narya-next-hole-subdivision end))
                      (nth 0 data)))
          (narya-create-hole-overlay hole-start (nth 2 data) number)
          (setq count (+ count 1))))
       ((eq (char-before) ?¿)           ; An unnumbered hole
        ;; Skip over its contents, which might look like comments or strings.
        (while (nth 0 (narya-next-hole-subdivision end))))
       ((eq (char-before) ?\")          ; A string
        (while (and (re-search-forward "[\"\\]" end 'limit)
                    (eq (char-before) ?\\))
          (when (< (point) end)
            (forward-char 1))))
       ((eq (char-after (match-beginning 0)) ?\{) ; A block comment
        (narya-skip-block-comment end))
       (t                               ; A line comment
        (skip-chars-forward "^\n" end))))
    count))

(defun narya-get-hole-overlay (pos)
  "Find the hole overlay that strictly contains POS, if any.
Does *not* find overlays that POS is at the beginning or end of (outside
the markers)."
  ;; `overlays-at' finds overlays we're at the beginning of, but not
  ;; those we're at the end of.  So we filter out the beginning ones.
  (cl-find-if
   (lambda (ovl)
     (and (overlay-get ovl 'narya-hole)
          (< (overlay-start ovl) pos (overlay-end ovl))))
   (overlays-at pos)))

(defvar font-lock-beg)
(defvar font-lock-end)

(defun narya-extend-font-lock-region ()
  "Extend the font-lock region so it includes any processed hole.
For unprocessed holes, you're on your own.
For `font-lock-extend-region-functions'; returns non-nil if the region
was changed."
  (let ((beg-ovl (narya-get-hole-overlay font-lock-beg))
        (end-ovl (narya-get-hole-overlay font-lock-end))
        (changed nil))
    (when (and beg-ovl (< (overlay-start beg-ovl) font-lock-beg))
      (setq font-lock-beg (overlay-start beg-ovl)
            changed t))
    (when (and end-ovl (> (overlay-end end-ovl) font-lock-end))
      (setq font-lock-end (overlay-end end-ovl)
            changed t))
    changed))

(defun narya-skip-comments-backwards ()
  "Skip backwards to the last non-whitespace, non-comment character."
  (let ((continue t)
	(line-comment nil)
	(block-comment nil))
    (while (and continue (> (point) (point-min)))
      (setq block-comment (numberp (nth 4 (syntax-ppss)))
	    line-comment (eq (nth 4 (syntax-ppss)) t))
      (backward-char 1)
      ;; Skip all whitespace and comments
      (unless (or (looking-at "[ \t\n]")
		  (nth 4 (syntax-ppss)))
	;; If our new character is not a whitespace or a comment, we're going to stop unless it's the beginning of a comment.
	(cond
	 (block-comment (backward-char 1))
	 (line-comment)
	 (t (setq continue nil))))))
  ;; Move back across the non-whitespace, non-comment character we found
  (forward-char 1))

(defconst narya-option-regexp "option\\_>"
  "Regexp matching the beginning of an \"option\" command, at point.")

(defun narya-parse-cmdstart ()
  "Parse a complete command, not including any comments that follow it.
For `proof-script-parse-function'.
Based on `proof-script-generic-parse-cmdstart'."
  (let ((case-fold-search proof-case-fold-search))
    (if (looking-at proof-script-comment-start-regexp)
	;; Find end of comment
        ;; Narya TODO: Why don't we iterate this moving past whitespace too?
	(if (proof-script-generic-parse-find-comment-end) 'comment)
    ;; Handle non-comments: assumed to be commands
    (when (looking-at proof-script-command-start-regexp)
      ;; We've got at least the beginnings of a command, skip past it
      (goto-char (match-end 0))
      ;; Find next command start or end of buffer, skipping over
      ;; command keywords that occur inside comments or strings (such
      ;; as a comment in the middle of a mutual definition that
      ;; contains the word "about" or "end").
      (when (or (let (found)
                  (while (and (setq found
                                    (and (re-search-forward proof-script-command-start-regexp nil 'movetolimit)
                                         (goto-char (match-beginning 0))))
                              (proof-buffer-syntactic-context))
                    (forward-char 1))
                  found)
                (eq (point) (point-max)))
        ;; If we're in an unclosed comment, back out of it
	(when (proof-looking-at-syntactic-context)
          (while (proof-looking-at-syntactic-context)
            (backward-char 1))
          ;; That backs up too far
          (forward-char 1))
        ;; Then back across complete comments
        (narya-skip-comments-backwards)
        'cmd)))))

(defun narya-option-command-p (cmd)
  "Non-nil if the command text CMD is an \"option\" command."
  (and (stringp cmd)
       (string-match-p (concat "\\`[ \t\n]*" narya-option-regexp) cmd)))

(defun narya-option-block-end ()
  "The end of the \"option\" command at the beginning of the buffer.
Return nil if the buffer doesn't begin with an \"option\" command."
  (save-excursion
    (goto-char (point-min))
    (forward-comment (buffer-size))
    (when (looking-at narya-option-regexp)
      (narya-parse-cmdstart)
      (point))))

(defun narya-process-option-block ()
  "Process the \"option\" command at the beginning of the script buffer.
Do nothing if anything in the buffer has already been processed.  The
options fix Narya's type theory, so they have to be processed before
anything else is sent to it, such as a term to normalize, that would
otherwise fix it with the default options."
  (let ((buffer (or proof-script-buffer
                    (and (derived-mode-p 'narya-mode) (current-buffer)))))
    (when buffer
      (with-current-buffer buffer
        (when (proof-locked-region-empty-p)
          (let ((end (narya-option-block-end)))
            (when end
              (save-excursion
                (goto-char end)
                (proof-assert-until-point))
              (proof-shell-wait))))))))

(defun narya-retract-target (target)
  "Retract the span TARGET as in `proof-retract-target', if it exists.
This can be added to an undo list without causing an error in case the
span has been deleted at undo time."
  (when (and target (overlay-buffer target))
    (proof-retract-target target nil nil)))

(defun narya-add-command-undo (span)
  "Add an undo entry causing retraction back to the supplied SPAN.
Don't add an extra entry if there is already an entry that will do this;
otherwise we end up undoing too much when commands are executing asynchronously."
  (let ((undos buffer-undo-list)
        (found nil))
    (while (and (car undos) (not found))
      (setq found (and (listp (car undos))
                       (eq (caar undos) 'apply)
                       (listp (cdar undos))
                       (eq (cadar undos) 'narya-retract-target)
                       (listp (cddar undos))
                       (caddar undos)
                       (overlay-buffer (caddar undos))
                       (< (overlay-start (caddar undos)) (overlay-start span)))
            undos (cdr undos)))
    (when (not found)
      (setq buffer-undo-list
            (cons (list 'apply 'narya-retract-target span) buffer-undo-list)))))

(defun narya-find-threeb-frames ()
  "Return a list of frames displaying both response and goals buffers.
Copied from Coq"
  (let* ((wins-resp (get-buffer-window-list proof-response-buffer nil t))
         (wins-gls (get-buffer-window-list proof-goals-buffer nil t))
         (frame-resp (mapcar #'window-frame wins-resp))
         (frame-gls (mapcar #'window-frame wins-gls)))
    (filtered-frame-list (lambda (x) (and (member x frame-resp) (member x frame-gls))))))

(defun narya-optimise-resp-windows ()
  "Resize response buffer to optimal size.
Only when three-buffer-mode is enabled.
Copied from Coq."
  (unless (memq 'no-response-display proof-shell-delayed-output-flags)
    ;; If there is no frame with goal+response then do nothing
    (when proof-three-window-enable
      (let ((threeb-frames (narya-find-threeb-frames)))
        (when threeb-frames
          (let ((pg-frame (car threeb-frames))) ; selecting one adequate frame
            (with-selected-frame pg-frame
              (let ((response-window (get-buffer-window proof-response-buffer t))
                    (goals-window (get-buffer-window proof-goals-buffer t)))
                (when (and response-window
                           (> (frame-height) 10))
                  (with-selected-window response-window
                    (with-current-buffer proof-response-buffer
                      (let* ((response-height (window-text-height response-window))
                             (goals-height (window-text-height goals-window))
                             (maxhgth (- (+ response-height goals-height)
                                         window-min-height))
                             (nline-resp ; number of lines we want for response buffer
                              (min maxhgth (max window-min-height ; + 1 for comfort
                                                (+ 1 (count-lines (point-max) (point-min)))))))
                        (unless (<= (- (frame-height) (window-height)) 2)
                          (shrink-window (- response-height nline-resp)))
                        (goto-char (point-min))
                        (recenter)))))))))))))

(defun narya-show-goal ()
  "Scroll the goal buffer to the end.
Some code copied from Coq."
  (unless (memq 'no-goals-display proof-shell-delayed-output-flags)
    (let ((pg-frame (car (narya-find-threeb-frames))))
      (with-selected-frame (or pg-frame (window-frame (selected-window)))
        (let ((goal-win (or (get-buffer-window proof-goals-buffer)
                            (get-buffer-window proof-goals-buffer t))))
          (if goal-win
              (with-selected-window goal-win
                (goto-char (point-max))
                (recenter (- 1)))))))))

(defvar narya-current-error-start nil)

(define-advice proof-shell-error-or-interrupt-action
    (:before (_err-or-int) narya-save-start)
  (save-excursion
    (proof-with-script-buffer
     ;; For an invisible command, there is no overlay, and no error highlighting.
     (let ((ovl (nth 0 (car proof-action-list))))
       (when ovl
         (goto-char (overlay-start ovl))
         (skip-chars-forward " \t\n")
         (setq narya-current-error-start (point-marker)))))))

(defface narya-error-face
  '((t (:foreground "red1" :underline t)))
  "Face used to highlight script errors in Narya."
  :group 'narya)

(defvar narya-error-overlays nil
  "List of overlays for error highlighting.")

(defun narya-highlight-error-range (start end)
  "Highlight the byte range START to END in the script buffer."
  (when (and start end)
    (let ((ovl (make-overlay start end)))
      (overlay-put ovl 'narya-error t)
      (overlay-put ovl 'face 'narya-error-face)
      (push ovl narya-error-overlays))))

(defun narya-clear-error-highlights ()
  "Remove all current error overlays."
  (mapc #'delete-overlay narya-error-overlays)
  (setq narya-error-overlays nil))

(defun narya-clear-error-highlights-on-edit (start end _length)
  "Clear error overlays if they intersect the edit.
For `after-change-functions' in Narya-mode buffers."
  (setq narya-error-overlays
        (seq-filter
         (lambda (ovl)
           (if (and (overlay-start ovl)
                    (overlay-end ovl)
                    (<= (overlay-start ovl) end)
                    (>= (overlay-end ovl) start))
               (progn (delete-overlay ovl) nil)
             t))
         narya-error-overlays)))

(defun narya-clear-error-highlights-on-visible-cmd ()
  "Clear error highlights whenever a non-invisible command is executed."
  (unless (member 'invisible (nth 3 (car proof-action-list)))
    (narya-clear-error-highlights)))

(add-hook 'proof-state-change-hook #'narya-clear-error-highlights-on-visible-cmd)
  
(defvar narya-startup-output nil
  "Output printed by Narya before its first prompt that hasn't been shown yet.
This consists of diagnostics, such as warnings about deprecated
command-line flags, issued while Narya started up.  ProofGeneral ignores
everything before the first prompt, so `narya-save-startup-output' saves
it here, and `narya-display-response' shows it with the first response.")

(defun narya-save-startup-output ()
  "Save the output that Narya printed before its first prompt, if any.
For `proof-shell-init-hook', which is run in the shell buffer once the
first prompt has been seen and `proof-marker' set after it."
  (when (eq proof-assistant-symbol 'narya)
    (setq narya-startup-output
          (save-excursion
            (goto-char proof-marker)
            (when (re-search-backward proof-shell-annotated-prompt-regexp nil t)
              (let ((str (string-trim-right
                          (buffer-substring-no-properties (point-min) (point)))))
                (unless (string-blank-p str) str)))))))

(add-hook 'proof-shell-init-hook #'narya-save-startup-output)

(defun narya-display-response (flags str)
  "Display the response STR, as `proof-shell-display-output-as-response' does.
If there is output from Narya's startup that hasn't been shown, put it
first.  It waits for a response that will actually be displayed, and
skips those of commands flagged with `narya-no-startup-output', such as
the \"chdir\" sent on activating scripting, whose response is
immediately replaced by that of the next command."
  (when (and narya-startup-output
             (not (memq 'no-response-display flags))
             (not (memq 'narya-no-startup-output flags)))
    (setq str (if (string-blank-p str)
                  narya-startup-output
                (concat narya-startup-output "\n\n" str))
          narya-startup-output nil))
  (proof-shell-display-output-as-response flags str))

(define-advice proof-add-to-queue
    (:after (&rest _) narya-startup-output)
  "Show Narya's startup output if this sends nothing to Narya.
This happens if scripting was activated, sending the \"chdir\", to
process only comments, as at the beginning of a buffer that starts with
a comment.  Then there is no other response for the startup output to
go with, so we display it again with the response to the \"chdir\"."
  (when (and (eq proof-assistant-symbol 'narya)
             narya-startup-output
             (null proof-action-list))
    (narya-display-response nil (or proof-shell-last-response-output ""))))

(defun narya-handle-output (_cmd string)
  "Parse and handle Narya's output STRING.
If called with an invisible command (such as `solve'), store hole data
in a global variable instead of creating overlays immediately.
Otherwise, create overlays for new holes.

This function also performs part of `proof-shell-handle-delayed-output''s
role, updating `proof-shell-last-output-kind' to avoid duplicated output
handling in Proof General."
  ;; Retrieve action information from `proof-action-list`.
  (let ((span (nth 0 (car proof-action-list)))
        (cmd (nth 1 (car proof-action-list)))
        (flags (nth 3 (car proof-action-list)))
        ;; Variables to mark positions in `string` as we parse.
        (rstart 0) (rend 0) (gstart 0) (gend 0) (dpos 0)
        ;; Temporary storage for hole data.
        (parsed-hole-data nil)
        (reformatted nil)
        (parenthesized nil))
    ;; Check for errors in the output first.
    (if (string-match proof-shell-error-regexp string)
        (progn
          (setq proof-shell-last-output-kind 'error
                ;; Start parsing the error numbers after the initial "^L[errors]^L" part
                rend (string-match "\f\\[errors\\]\f\n" string))
          ;; This should only be set for non-invisible commands.
          (when narya-current-error-start
            (proof-with-script-buffer
             (let ((cmd-start-bytes (position-bytes narya-current-error-start))
                   (pos rend))
               ;; Parse all the error pairs (start-byte, end-byte)
               (while (string-match "\\([0-9]+\\) \\([0-9]+\\)" string pos)
                 (setq pos (match-end 0))
                 (let ((start-byte (string-to-number (match-string 1 string)))
                       (end-byte (string-to-number (match-string 2 string))))
                   (narya-highlight-error-range
                    (byte-to-position (+ cmd-start-bytes start-byte))
                    (byte-to-position (+ cmd-start-bytes end-byte)))))))
            ;; We nil it out so that subsequent invisible commands won't see it.
            (setq narya-current-error-start nil))
          ;; An "option" command that disagrees with a type theory fixed
          ;; by commands that have since been retracted (or failed) can
          ;; only succeed after restarting Narya, so we offer to do that.
          ;; Other errors from "option" commands, such as a misplaced or
          ;; second one, wouldn't be fixed by restarting.  We ask from a
          ;; timer, since we are in a process filter here.
          (when (string-match-p "error\\[E2327\\]" string)
            (run-with-timer
             0 nil
             (lambda ()
               (when (and (proof-shell-live-buffer)
                          (not proof-shell-exit-in-progress)
                          (y-or-n-p "The type theory can only be changed by restarting Narya.  Restart it? "))
                 (narya-clear-error-highlights)
                 (proof-shell-exit t)
                 (message "Narya restarted: process the buffer again")))))
          (narya-display-response flags (substring string rstart rend)))
      ;; If no errors, proceed with normal processing.
      ;; Check for the goals marker in the output, setting positions to slice
      ;; out goals and data sections.
      (when (string-match "\x0C\\[goals\\]\x0C\n" string rstart)
        (setq rend (match-beginning 0)
              gstart (match-end 0))
        (string-match "\x0C\\[data\\]\x0C\n" string gstart)
        (setq gend (match-beginning 0)
              dpos (match-end 0))
        ;; Find out whether Narya parenthesized the term
        (string-match "\\(un\\)?parenthesized\n" string dpos)
        (setq dpos (match-end 0))
        (setq parenthesized (not (match-string 1 string)))
        ;; Get the current instant number
        (string-match "\\([[:digit:]]+\\)\n" string dpos)
        (setq dpos (match-end 0))
        (if span (overlay-put span 'instant
                              (string-to-number (match-string 1 string))))
        ;; Parse hole data from the data section.  This will only be
        ;; used if we are *not* reformatting commands/holes, since the
        ;; reformatted version contains ⁇0? markers for hole positions
        ;; and numbers.
        (setq parsed-hole-data
              (cl-loop while (string-match "^\\([0-9]+\\) \\([0-9]+\\) \\([0-9]+\\).*\n" string dpos)
                       collect (let* ((hole (string-to-number (match-string 1 string)))
                                      (hstart-offset (string-to-number (match-string 2 string)))
                                      (hend-offset (string-to-number (match-string 3 string))))
                                 (setq dpos (match-end 0))
                                 (list hstart-offset hend-offset hole))))
        ;; Now grab the reformatting info
        (string-match "\x0C\\[reformat\\]\x0C\n" string dpos)
        ;; Remove trailing newlines and trailing spaces on any line
        (setq reformatted (substring string (match-end 0)))
        ;; Handle parsed hole data based on the visibility of the command
        (if (member 'invisible flags)
            ;; For invisible commands ("solve"), store the parsed data globally, both the holes and the reformatted term
            (setq narya-pending-hole-positions parsed-hole-data
                  narya-pending-reformatted reformatted
                  narya-pending-parenthesized parenthesized)
          ;; For visible commands, create overlays directly
          (when (and span (overlay-buffer span))
            (proof-with-script-buffer
             (if (and narya-reformat-commands (not (equal reformatted "")))
                 ;; If we are reformatting commands, replace the old command with the new one.
                 (let ((inhibit-read-only t)
                       (start (set-marker (make-marker) (overlay-start span)))
                       (end (set-marker (make-marker) (overlay-end span))))
                   (save-excursion
                     ;; ProofGeneral automatically excludes inter-command comments from the span, but we
                     ;; have to move forward past spaces and newlines to get to the actual command start.
                     (goto-char start)
                     (while (looking-at "[ \t\n]")
                       (forward-char 1))
                     ;; We also skip backwards across any indent to include it in the command being replaced, 
                     ;; since the Narya reformatter will insert indentation if necessary (e.g. if we are in a section).
                     ;; And we insert a blank line if we aren't at the beginning of a line.
                     ;; It would be nice to also insert an extra newline if there isn't any blank line between
                     ;; the previous command and this one, but that would be too much work for now.
                     (skip-syntax-backward " ")
                     (unless (bolp)
                       (insert "\n\n"))
                     (set-marker start (point))
                     ;; Now we replace the old command with the new one.  But if they are the same, we do nothing,
                     ;; so that the buffer doesn't get marked "modified".
                     (let ((pos (count-screen-lines (window-start) end)))
                       (unless (equal reformatted (buffer-substring-no-properties (point) end))
                         (insert reformatted)
                         (delete-region (point) end))
                       ;; In the reformatted command, its holes were printed using the ⁇0? syntax.
                       (narya-create-marked-hole-overlays start end)
                       ;; Add an undo item so that if the reformatting is undone, ProofGeneral will also retract the Narya command.
                       (narya-add-command-undo span)
                       (if (>= pos (window-height))
                           (recenter)
                         ;; Apparently count-screen-lines is 1-based, but recenter is 0-based.
                         (recenter (- pos 1))))))
               ;; If we are not reformatting commands, we just have to
               ;; create the hole overlays, and without the ⁇0? flags
               ;; we have to use the info from the [data] block.
               (let ((inhibit-read-only t)
                     (bpos (position-bytes (save-excursion
                                             (goto-char (overlay-start span))
                                             (skip-chars-forward " \t\n")
                                             (point)))))
                 (narya-create-hole-overlays bpos parsed-hole-data)))))))
      ;; Handle the goals section output if `proof-shell-exec-loop` is active
      (when (proof-shell-exec-loop)
        (setq proof-shell-last-goals-output (substring string gstart gend))
        (narya-display-response flags (substring string rstart rend))
        (unless (memq 'no-goals-display flags)
          ;; In May 2025, pg-goals-display added a third argument.  For now, we stay backwards-compatible.
          (if (= (car (func-arity 'pg-goals-display)) 3)
              (pg-goals-display proof-shell-last-goals-output t nil)
            (with-suppressed-warnings ((callargs pg-goals-display))
              (pg-goals-display proof-shell-last-goals-output t)))))
      ;; Update output kind to avoid redundant handling by `proof-shell-handle-delayed-output`
      (setq proof-shell-last-output-kind 'goals))
    ;; Optionally handle proof tree output
    (when proof-tree-external-display
      (proof-tree-handle-delayed-output proof-shell-old-proof-marker-position cmd flags span))
    ;; Since we have set `proof-shell-last-output-kind', ProofGeneral
    ;; doesn't set `proof-shell-delayed-output-flags', which the hooks
    ;; consult, so we bind it to the flags of this command.
    (let ((proof-shell-delayed-output-flags flags))
      (run-hooks 'proof-shell-handle-delayed-output-hook))))

(defun narya-delete-undone-holes ()
  "Delete overlays for holes that are (now) outside the processed region."
  (let ((pend (proof-unprocessed-begin))
        (inhibit-read-only t))
    (setq narya-hole-overlays
	  (seq-filter
	   (lambda (ovl)
	     (if (and (overlay-start ovl) (< (overlay-start ovl) pend))
		 t
	       (narya-delete-hole-overlay ovl)
	       nil))
	   narya-hole-overlays))))

;; Use Asai's ANSI coloring of error messages
(defun narya-insert-and-color-text (&rest args)
  (let ((start (point)))
    (apply 'insert args)
    (ansi-color-apply-on-region start (point))))

;; Proof General doesn't declare these, although `proof-easy-config' uses them.
(defvar proof-goals-syntax-table-entries)
(defvar proof-response-syntax-table-entries)

;; Easy configuration
(proof-easy-config
 ;; The two names below should be the same as in `proof-assistant-table' above
 'narya "Narya"      
 proof-prog-name                       "narya"
 narya-prog-args                       `("-proofgeneral")
 proof-toolbar-enable                  t
 
 ;; when not nil, a space is added to the beginning of the previous line at each new line transition.
 narya-script-indent                   nil  
 
 ;; Syntax and font-lock
 proof-script-syntax-table-entries     narya-mode-syntax-table-entries
 proof-script-font-lock-keywords       narya-script-font-lock-keywords
 proof-goals-syntax-table-entries      narya-mode-syntax-table-entries
 proof-goals-font-lock-keywords        narya-script-font-lock-keywords
 proof-response-syntax-table-entries   narya-mode-syntax-table-entries
 proof-response-font-lock-keywords     narya-script-font-lock-keywords
 
 ;; Comment syntax
 proof-script-comment-start            "`"       ;; For line comments
 proof-script-comment-end              ""        ;; For line comments
 ;; So far, it appears that it really does work for these two to be separately disjunctive.
 proof-script-comment-start-regexp     "{`\\|`"  ;; Matches either block or line comment start
 proof-script-comment-end-regexp       "`}\\|\n" ;; Matches either block comment end or newline for line comments
 comment-quote-nested                  nil			 ;; Nested comments are allowed
 
 ;; Commands
 proof-script-command-start-regexp     narya-commands
 proof-script-parse-function           'narya-parse-cmdstart

 ;; Undo
 proof-ignore-for-undo-count           narya-ignore-for-undo-count
 proof-undo-n-times-cmd                "undo %s\n\x0C" ;; has to end with a formfeed to terminate a PG-mode command
 proof-state-preserving-p              'narya-state-preserving-p
 ;; The difference between proof-count-undos-fn and proof-find-and-forget-fn seems to be that the former is called iff staying inside a single proof.  However, as far as I can see, for Narya the default value of the former also works for the latter.
 proof-find-and-forget-fn              'proof-generic-count-undos

 ;; multiple file management
 proof-no-fully-processed-buffer       t
 ;; TODO: more?

 ;; Delimiting input commands
 ;; Narya allows internal CR in interactive command, and has line-comments ended by CR that could appear internally to a command, so we *have* to leave the CRs in place.  The preprocessing function adds a formfeed as an end-of-command marker instead.
 proof-shell-strip-crs-from-input      nil
 proof-script-preprocess               'narya-script-preprocess
 ;; This won't get used for parsing commands since proof-script-command-start-regexp takes priority, but it will get added automatically to the end of minibuffer-read commands.
 proof-terminal-string                 "\n\x0C\n"
 proof-shell-auto-terminate-commands   t
 ;; Detect holes for goals buffer
 ;; proof-shell-start-goals-regexp        "\x0C\\[holes\\]\x0C\n\\(\\)"
 ;; proof-shell-end-goals-regexp          "\x0C\\[data\\]\x0C\n"
 proof-shell-handle-output-system-specific 'narya-handle-output
 ;; We don't have "save" commands yet, so silence the warning about their absence.
 proof-save-command-regexp             ""
 proof-really-save-command-p           (lambda (_span _cmd) nil)

 ;; Silencing unnecessary output (TODO)
                                        ;proof-shell-start-silent-cmd          ""
                                        ;proof-shell-stop-silent-cmd           ""

 ;; Parsing output
 ;; The PG-mode prompt doesn't need to be human-readable or writeable, so we use formfeed characters to ensure no accidental collisions with ordinary output.
 proof-shell-annotated-prompt-regexp   "\x0C\\[narya\\]\x0C"
 proof-shell-error-regexp              "^ ￫ .*\\(error\\|bug\\)" ; the .* skips the ANSI color codes
 proof-shell-truncate-before-error     nil
 proof-script-color-error-messages     nil
 pg-insert-text-function               'narya-insert-and-color-text

 ;; interactive proof (TODO)
                                        ;proof-shell-proof-completed-regexp    ""
                                        ;proof-shell-start-goals-regexp        ""
                                        ;proof-shell-end-goals-regexp          ""

 ;; Settings for generic user-level commands
 proof-assistant-home-page             "https://github.com/gwaithimirdain/narya/"
 )

;; The Emacs comment functions are a bit weird and inconsistent.
;; comment-dwim (M-;) checks if the line is empty.
;; - if the line is empty:
;;   - if comment-insert-comment-function is non-nil, it calls that.
;;   - otherwise, it directly inserts comment-start and comment-end.
;; - if the line is not empty, it calls comment-indent.
;; comment-indent *also* checks if comment-insert-comment-function is non-nil.
;; - if so, it calls it.
;; - if not, it *also* checks whether the line is empty.
;;   - if so, it inserts block-comment-start and block-comment end.
;;   - if not, it inserts comment-start and comment-end.
;; Thus, to avoid infinite loops and get block comments exactly on empty lines, we define our value of comment-insert-comment-function as follows:
(defun narya-insert-comment ()
  ;; If the line is empty,
  (if (save-excursion (beginning-of-line) (looking-at "\\s-*$"))
      ;; Directly insert block-comment-start and block-comment-end, like comment-dwim does but using the block ones.
      (progn
	(indent-according-to-mode)
        (insert (comment-padright block-comment-start nil))
        (save-excursion
          (insert (comment-padleft block-comment-end nil))
          (indent-according-to-mode)))
    ;; Otherwise, call comment-indent, but dynamically unbinding comment-insert-comment-function so that we don't get called again in an infinite loop.
    (let ((comment-insert-comment-function nil))
      (comment-indent))))

;; Make commenting out regions use block comments.
(defun narya-comment-region (beg end &optional arg)
  (let ((comment-start block-comment-start)
	(comment-end block-comment-end)
	(comment-continue "")
	(comment-style 'extra-line))
    (comment-region-default beg end arg)))

(defun narya-chdir-to-current-file ()
  "Change Narya's current directory to that of the current buffer file.
This is sent when scripting is activated.  Unless that was done
interactively, as by `proof-toggle-active-scripting', it is usually just
before a command whose response replaces the one to this, so it is
flagged as not getting Narya's startup output; see
`narya-display-response'.  If no command follows, the startup output is
shown with this response after all, by the advice
`proof-add-to-queue@narya-startup-output'."
  (defvar activated-interactively)    ; bound by `proof-activate-scripting'
  (apply #'proof-shell-invisible-command
         (concat "chdir " (prin1-to-string (file-name-directory (buffer-file-name))))
         t nil
         (unless (and (boundp 'activated-interactively) activated-interactively)
           '(narya-no-startup-output))))

(defun narya-mode-extra-config ()
  (set (make-local-variable 'block-comment-start) "{` ")
  (set (make-local-variable 'block-comment-end) " `}")
  (set (make-local-variable 'comment-insert-comment-function) 'narya-insert-comment)
  (set (make-local-variable 'comment-region-function) 'narya-comment-region)
  (add-hook 'proof-state-change-hook 'narya-delete-undone-holes)
  ;; These have to go in this order, or optimizing the windows will recenter the goal window
  (add-hook 'proof-shell-handle-delayed-output-hook 'narya-show-goal)
  (add-hook 'proof-shell-handle-delayed-output-hook 'narya-optimise-resp-windows)
  (modify-syntax-entry ? " ")           ; Why is this necessary?
  (setq font-lock-multiline t)
  (add-to-list 'font-lock-extend-region-functions 'narya-extend-font-lock-region)
  (add-hook 'proof-activate-scripting-hook 'narya-chdir-to-current-file)
  (add-hook 'after-change-functions 'narya-clear-error-highlights-on-edit nil t)
  (add-hook 'after-change-functions 'narya-update-hole-delimiters nil t))

(add-hook 'narya-mode-hook 'narya-mode-extra-config)

;; Don't retract the processed region when editing in a hole contents.
(define-advice proof-retract-before-change
    (:before-until (beg end) narya-holes)
  (let ((ovl (cl-find-if (lambda (ovl) (and (overlay-get ovl 'narya-hole) ))
                         (overlays-in beg end))))
    ;; If the user is trying to delete the starting or ending marker but not the whole goal, signal a read-only error.
    (and ovl
         (or (< (overlay-start ovl) beg) (< end (overlay-end ovl)))
         (or (<= beg (overlay-start ovl)) (<= (overlay-end ovl) end))
         (signal 'text-read-only nil))
    ;; Otherwise, if they're editing entirely within the overlay, don't retract.
    (and ovl (< (overlay-start ovl) beg) (< end (overlay-end ovl)))))

;; The "option" command at the beginning of a buffer fixes Narya's type
;; theory, which can't be changed afterwards, so it can't be retracted
;; without restarting Narya.  When a retraction would retract it, we
;; offer to do that instead.  Otherwise we refuse, which also prevents an
;; edit in the locked region that would have caused the retraction.
;;
;; Killing Narya (whether by restarting it here or otherwise) deactivates
;; scripting, which retracts a partly processed buffer (and with
;; `proof-no-fully-processed-buffer', also a fully processed one).  Then we
;; do nothing: Narya needn't be told, and the locked regions and holes are
;; cleared once it's gone.  Asking again would restart Narya recursively.
(define-advice proof-retract-target
    (:around (orig target undo-action displayflags) narya-options)
  (cond
   ((not (eq proof-assistant-symbol 'narya))
    (funcall orig target undo-action displayflags))
   (proof-shell-exit-in-progress nil)
   ((not (cl-some (lambda (ovl) (narya-option-command-p (overlay-get ovl 'cmd)))
                  (overlays-in (span-start target) (proof-unprocessed-begin))))
    (funcall orig target undo-action displayflags))
   ((y-or-n-p "Retracting \"option\" commands requires restarting Narya.  Restart it? ")
    ;; Killing the process removes the locked regions of all buffers.
    (proof-shell-exit t))
   (t (user-error "\"option\" commands can't be retracted without restarting Narya"))))

(defvar-local narya-declined-prog-args nil
  "The values of `narya-prog-args' the user last declined to reset.
A list (CURRENT NEW) of its value and the one its local variables give,
so that `narya-check-prog-args' doesn't ask again about the same ones.")

(defun narya-local-prog-args ()
  "The value of `narya-prog-args' given by the current buffer's local variables.
Return (SOURCE . VALUE), where SOURCE is `file' if the file's local
variables (the -*- line or a Local Variables list) set it, otherwise
`dir' if directory-local variables set it, otherwise `default' if its
current local value was set by local variables, and VALUE is the value
they give it, which for `default' is its global value.  Return nil if
the local variables don't determine its value, or can't be read."
  (let ((enable-local-variables
         (and local-enable-local-variables enable-local-variables))
        (usable (lambda (spec)
                  (and spec
                       (not (memq 'narya-prog-args ignored-local-variables))
                       (not (member spec ignored-local-variable-values))
                       (or (not (eq enable-local-variables :safe))
                           (safe-local-variable-p (car spec) (cdr spec)))
                       spec))))
    (when enable-local-variables
      (condition-case nil
          (let ((file (and (not (inhibit-local-variables-p))
                           (funcall usable
                                    ;; As in `hack-local-variables', a Local
                                    ;; Variables list overrides the -*- line.
                                    (assq 'narya-prog-args
                                          (append (hack-local-variables--find-variables 'no-mode)
                                                  (hack-local-variables-prop-line 'no-mode))))))
                (dir (funcall usable
                              (assq 'narya-prog-args
                                    (cdr (hack-dir-local--get-variables nil))))))
            (cond
             (file (cons 'file (cdr file)))
             (dir (cons 'dir (cdr dir)))
             ((assq 'narya-prog-args file-local-variables-alist)
              (cons 'default (default-value 'narya-prog-args)))))
        (error nil)))))

(defun narya-check-prog-args ()
  "Offer to reset `narya-prog-args' if it's stale with respect to local variables.
This happens if the -*- line or Local Variables list (or the directory
local variables) has been edited since the file was visited, or the
variable has been set by hand.  If the user declines, don't ask again
until one of the values changes."
  (let ((local (narya-local-prog-args)))
    (when (and local
               (not (equal narya-prog-args (cdr local)))
               (not (equal narya-declined-prog-args
                           (list narya-prog-args (cdr local)))))
      (if (y-or-n-p
           (if (eq (car local) 'default)
               (format "Local variables no longer set `narya-prog-args'; reset it from %S to %S? "
                       narya-prog-args (cdr local))
             (format "%s local variables set `narya-prog-args' to %S, but it is %S.  Reset it? "
                     (if (eq (car local) 'file) "The file's" "Directory")
                     (cdr local) narya-prog-args)))
          (progn
            (setq file-local-variables-alist
                  (assq-delete-all 'narya-prog-args file-local-variables-alist))
            (if (eq (car local) 'default)
                (kill-local-variable 'narya-prog-args)
              (setq-local narya-prog-args (cdr local))
              (push (cons 'narya-prog-args (cdr local)) file-local-variables-alist))
            (setq narya-declined-prog-args nil))
        (setq narya-declined-prog-args (list narya-prog-args (cdr local)))))))

;; Narya can only talk to ProofGeneral when given "-proofgeneral", so we
;; make sure it is, even if `narya-prog-args' has been set (perhaps by
;; local variables) without it.  We add it only while starting Narya,
;; rather than changing the variable, which would then disagree with the
;; local variables that set it (see `narya-check-prog-args').
(define-advice proof-shell-start
    (:around (orig &rest args) narya-proofgeneral-flag)
  (if (and (eq proof-assistant-symbol 'narya)
           (not (member "-proofgeneral" narya-prog-args)))
      (let ((narya-prog-args (cons "-proofgeneral" narya-prog-args)))
        (apply orig args))
    (apply orig args)))

;; Each buffer may need Narya started differently: its "option" command
;; fixes the type theory, which a previous buffer may already have fixed
;; differently (or a query fixed with the default options), and
;; `narya-prog-args' may be set locally.  So activating scripting in a
;; buffer restarts Narya if it's running, after checking that
;; `narya-prog-args' agrees with the local variables.  Killing Narya
;; deactivates scripting in the previously active buffer, retracting it
;; without telling Narya (see above), as PG would have done anyway
;; because of `proof-no-fully-processed-buffer'.  Then
;; `proof-activate-scripting' starts a new Narya.
(define-advice proof-activate-scripting
    (:before (&rest _) narya-restart)
  (when (and (eq proof-assistant-symbol 'narya)
             (eq proof-buffer-type 'script)
             (not (eq (current-buffer) proof-script-buffer))
             (not proof-shell-exit-in-progress))
    (when (and (proof-shell-live-buffer) proof-shell-busy)
      (error "Proof process busy!"))
    (narya-check-prog-args)
    (when (proof-shell-live-buffer)
      (proof-shell-exit t))))

;; Interactive commands

(defun narya-next-hole ()
  "Move point to the next open hole, if any."
  (interactive)
  ;; Get the overlay of the current hole, *including* if we're at the beginning.
  (let* ((ovl (cl-find-if (lambda (ovl) (overlay-get ovl 'narya-hole)) (overlays-at (point))))
         (pos (if ovl
                  (if (= (point) (overlay-start ovl))
                      ;; But if we're at the start, go to *this* overlay.
                      (point)
                    (next-single-char-property-change (overlay-end ovl) 'narya-hole))
                (next-single-char-property-change (point) 'narya-hole))))
    (if (< pos (point-max))
        ;; Go to the beginning of that hole's interior.
        (goto-char (+ pos 1))
      (message "No more processed holes."))))

(defun narya-previous-hole ()
  "Move point to the previous open hole, if any."
  (interactive)
  ;; Get the overlay of the current hole.  This does *not* include if we're at the end.
  (let* ((ovl (cl-find-if (lambda (ovl) (overlay-get ovl 'narya-hole)) (overlays-in (- (point ) 1) (point))))
         (pos (if ovl
                  (if (= (point) (overlay-end ovl))
                      (point)
                    (previous-single-char-property-change (overlay-start ovl) 'narya-hole))
                (previous-single-char-property-change (point) 'narya-hole))))
    (if (> pos (point-min))
        ;; Go back to the beginning of that hole.
        (goto-char (+ (previous-single-char-property-change pos 'narya-hole) 1))
      (message "No more holes."))))

(defun narya-show-hole ()
  "Show the goal and context for the current open hole, if any."
  (interactive)
  (let ((n (get-char-property (point) 'narya-hole)))
    (if n
	(proof-shell-invisible-command (concat "show hole " (number-to-string n)))
      (message "Place the cursor in a hole to use this command."))))

(defun narya-show-all-holes ()
  "Show the goal and context for all open holes."
  (interactive)
  (proof-shell-invisible-command "show holes"))

(defun narya-current-hole-contents ()
  "Get the contents of the current subdivision of the current hole."
  (let ((ovl (narya-get-hole-overlay (point)))
        (pos (point))
        start data
        (result nil))
    (when ovl
      (save-excursion
        (goto-char (+ (overlay-start ovl) 1))
        (while (not result)
          (setq start (point))
          (setq data (narya-next-hole-subdivision (overlay-end ovl)))
          (when (or (not data)
                    (>= (nth 2 data) pos))
            (setq result (buffer-substring-no-properties start (nth 1 data)))))
        (string-trim result)))))

(defun narya-hole-subdivisions (ovl)
  "Parse and return the non-empty subdivisions in a hole overlay, if any.
Here \"empty\" means containing only whitespace; comments are nonempty."
  (let ((subdivisions nil)
        start data str)
    (save-excursion
      (goto-char (+ (overlay-start ovl) 1))
      (setq start (point))
      (while (setq data (narya-next-hole-subdivision (overlay-end ovl)))
        (setq str (string-trim
                   (buffer-substring-no-properties start (nth 1 data))))
        (unless (equal str "")
          (setq subdivisions (nconc subdivisions (list str))))
        (setq start (point)))
      subdivisions)))

(defun narya-choose-delimited-term (terms prompt extra)
  "Given a hole overlay, prompt the user to choose one of the terms in it."
  (let* ((concatenated nil)
         (n 0)
         (tempbuf (generate-new-buffer "narya terms"))
         (tempwin (display-buffer tempbuf))
         choice concatn entern extran)
    (unwind-protect
        (progn
          (with-current-buffer tempbuf
            (insert "The current hole contains more than one term.\nChoose one (the others will be discarded):\n\n")
            ;; Extra
            (setq extran n)
            (when extra
              (insert "(" (int-to-string extran) ") " extra "\n")
              (setq n (+ n 1)))
            (setq terms
                  (mapcan (lambda (term)
                            (setq term (string-trim term))
                            ;; Skip empty subdivisions
                            (if (equal term "")
                                nil
                              (insert "(" (int-to-string n) ") ")
                              (if (> (length term) 40)
                                  (insert (substring term 0 40) "...")
                                (insert term))
                              (insert "\n")
                              (setq n (+ n 1))
                              ;; Terms after the first are being
                              ;; applied as arguments to the first, so
                              ;; they may need parentheses.
                              (setq concatenated
                                    (if concatenated
                                        (concat (narya-terminate-line-comment concatenated) " "
                                                (narya-parenthesize-term term))
                                      term))
                              (list term)))
                          terms))
            ;; Concatenated
            (setq concatn n)
            (insert "(" (int-to-string n) ") ")
            (if (> (length concatenated) 40)
                (insert (substring concatenated 0 40) "...")
              (insert concatenated))
            (insert " (all terms concatenated)\n")
            (setq n (+ n 1))
            ;; Enter new one
            (setq entern n)
            (insert "(" (int-to-string n) ") enter new term\n"))
          (while (not choice)
            (setq choice (ignore-errors (read-from-minibuffer prompt nil nil t t)))
            (setq choice (and (integerp choice) (>= choice 0) (<= choice n) choice))
            (unless choice
              (message "Please enter an integer between 0 and %d." n)
              (sit-for 1)))
          (cond
           ((= choice concatn) concatenated)
           ((= choice entern) (read-from-minibuffer prompt nil nil nil nil nil t))
           ((and extra (= choice extran)) "_")
           (t (string-trim (nth choice terms)))))
      (quit-window t tempwin))))

(defun narya-get-hole-term (hole-overlay prompt multiprompt extra)
  "Get a term to solve or split with from the hole contents, perhaps prompting."
  (let ((subdivisions (narya-hole-subdivisions hole-overlay)))
    (cond
     ((not subdivisions)
      (read-from-minibuffer prompt nil nil nil nil nil t))
     ((not (cdr subdivisions))
      (read-from-minibuffer prompt (narya-current-hole-contents) nil nil nil nil t))
     (t
      (narya-choose-delimited-term subdivisions multiprompt extra)))))

(defun narya-solve-hole ()
  "Solve the current hole with a user-provided term."
  (interactive)
  ;; Check for an overlay marking the current hole at point.
  (let ((hole-overlay (narya-get-hole-overlay (point))))
    ;; If no hole overlay is found, prompt the user to place the cursor on a hole.
    (if (not hole-overlay)
        (message "Place the cursor in a hole to use this command.")
      ;; Otherwise, proceed to solve the hole, perhaps with a user-provided term.
      (let ((term (narya-get-hole-term hole-overlay "Solve hole with: " "Solve hole with: " nil)))
        (narya-solve-hole-with hole-overlay term)))))

(defun narya-solve-hole-with (hole-overlay term)
  (let ((column (current-column)))
    ;; Send the solution command invisibly to the proof shell, synchronously.
    (proof-shell-invisible-command
     (format "solve %d %d := %s" (overlay-get hole-overlay 'narya-hole) column term) t)
    ;; Check for errors in the proof shell output.
    (if (eq proof-shell-last-output-kind 'error)
        (message "You entered an incorrect term.")
      ;; If no errors, insert the solution term at the hole position and update overlays.
      (atomic-change-group
        (goto-char (overlay-start hole-overlay))
        (let ((inhibit-read-only t)
              (insert-start (point))
              (byte-insert-start (position-bytes (point)))
              (cmd-span (span-at (point) 'type))
              (shift 0))
	  ;; Insert the term and delete the hole.  We do it in this
	  ;; order so that if the hole is at the very end of the
	  ;; processed region, the inserted term will end up
	  ;; *inside* the processed region.
          (if narya-reformat-commands
              ;; If we're splitting or reformatting holes, insert the reformatted version.
              (let ((spaces (concat "\n" (make-string column ? ))))
                (insert (string-replace "\n" spaces narya-pending-reformatted)))
            ;; If we're not reformatting holes, check whether the
            ;; reformatted version would have put new parentheses
            ;; around the term, and if so put parentheses around
            ;; the user's term.  If the term ends in a line comment,
            ;; then anything after it has to go on a new line.
            (let ((newline (if (narya-ends-in-line-comment-p term)
                               ;; We're at the start of the hole.
                               (concat "\n" (make-string (current-column) ? ))
                             "")))
              (if narya-pending-parenthesized
                  (progn
                    (insert "(" term newline ")")
                    (setq shift 1))
                (insert term)
                (unless (save-excursion
                          (goto-char (overlay-end hole-overlay))
                          (looking-at-p "[ \t]*$"))
                  (insert newline)))))
          (let ((insert-end (point-marker))
                ;; The numbers of the new holes created by the term.
                ;; We read these off before reformatting the command,
                ;; since that overwrites narya-pending-hole-positions.
                (new-holes (mapcar (lambda (pos) (nth 2 pos))
                                   narya-pending-hole-positions)))
            (delete-region (point) (overlay-end hole-overlay))
            ;; Delete the overlay for the solved hole and update the hole list.
            (narya-delete-hole-overlay hole-overlay)
            (setq narya-hole-overlays (delq hole-overlay narya-hole-overlays))
            ;; Create new overlays from holes in the new term.
            (if narya-reformat-commands
                ;; If the new term was reformatted, then its holes
                ;; were printed using the ⁇0? syntax, so they will be
                ;; found when we reformat the whole command, which
                ;; also places the cursor for us.
                (narya-reformat-command cmd-span (copy-marker insert-start) new-holes)
              ;; Otherwise, we get the hole position information
              ;; from the [data] block.
              (narya-create-hole-overlays (+ byte-insert-start shift)
                                          narya-pending-hole-positions)
              (setq narya-pending-hole-positions nil)
              ;; The rest is done by narya-reformat-command when we
              ;; call that, but here we have to do it ourselves.
              ;;
              ;; First we add an Emacs undo action so that if the
              ;; "solve" command is undone in Emacs, PG will rewind
              ;; past the command containing the hole.  This is the
              ;; only sensible course of action, since the Narya
              ;; "solve" command can't be undone.
              (narya-add-command-undo cmd-span)
              ;; Then we position the cursor in the first new hole,
              ;; or at the start of the new term if there are none.
              (narya-goto-new-hole insert-start insert-end new-holes))
            (message "Hole solved.")))))))

(defun narya-split-hole ()
  "Split in the current hole, prompting the user to edit and then solving."
  (interactive)
  (let ((hole-overlay (narya-get-hole-overlay (point))))
    (if (not hole-overlay)
        (message "Place the cursor in a hole to use this command.")
      (let* ((userterm (narya-get-hole-term
                        hole-overlay
                        "Split on term (leave blank to split on goal): "
                        "Split on term: "
                        "none (split on goal)"))
             (term (if (equal userterm "") "_" userterm)))
        (proof-shell-invisible-command
         (format "split %d := %s" (overlay-get hole-overlay 'narya-hole) term) t)
        (if (eq proof-shell-last-output-kind 'error)
            (message "You entered an incorrect term.")
          ;; Now we prompt the user to edit the term, and pass off the edited version to solve.
          (setq term (read-from-minibuffer "Solve with term: " narya-pending-reformatted nil nil nil nil t))
          (narya-solve-hole-with hole-overlay term))))))

(defun narya-echo-or-synth (cmd prompt)
  (narya-process-option-block)
  (let* ((contents (narya-current-hole-contents))
         (term (read-from-minibuffer prompt contents nil nil nil nil t))
         (n (get-char-property (point) 'narya-hole))
         (command (concat cmd " "
                          (if n (concat "in " (number-to-string n) " ") "")
                          term)))
    (proof-shell-invisible-command command)))

(defun narya-echo ()
  "Normalize and display the value and type of a term.
If cursor is over a hole, the term is interpreted in the context of that hole."
  (interactive)
  (narya-echo-or-synth "echo" "Term to normalize: "))

(defun narya-synth ()
  "Display the type of a term.
If cursor is over a hole, the term is interpreted in the context of that hole."
  (interactive)
  (narya-echo-or-synth "synth" "Term to synthesize: "))

(defun narya-about ()
  "Display the definition of a term, if possible.
If cursor is over a hole, the term is interpreted in the context of that hole."
  (interactive)
  (narya-echo-or-synth "about" "Term to explicate: "))

(defun narya-insert-hole-numbers (start end)
  "Insert hole-number labels ⁇n in front of hole overlays from START to END."
  (save-excursion
    (dolist (ovl (overlays-in start end))
      (let ((n (overlay-get ovl 'narya-hole)))
        (when n
          (goto-char (overlay-start ovl))
          (insert "⁇" (number-to-string n)))))))

(defun narya-goto-new-hole (start end new-holes)
  "Move point into the first hole from START to END numbered in NEW-HOLES.
If there is no such hole, move point to START instead."
  (let ((pos (cl-loop for ovl in (overlays-in start end)
                      for n = (overlay-get ovl 'narya-hole)
                      when (and n (memq n new-holes))
                      minimize (overlay-start ovl))))
    ;; Go to the beginning of that hole's interior.
    (goto-char (if pos (1+ pos) start))))

(defun narya-reformat-command (&optional ovl focus focus-holes)
  "Reformat the command with overlay OVL in the processed region.
Defaults to the command containing point.

If FOCUS is a position in the command, then afterwards point is
placed in the first hole after the reformatted location of FOCUS
whose number is in FOCUS-HOLES, or if there is no such hole,
at the reformatted location of FOCUS itself.  Otherwise, point is placed in the
first hole of the command, if any."
  (interactive)
  ;; Find the current PG 'cmd overlay
  (let ((ovl (or ovl
                 (cl-find-if (lambda (o) (overlay-get o 'cmd))
                             (overlays-at (point))))))
    (if ovl
        ;; That overlay appears to include preceding whitespace (but
        ;; not comments).  We make our own markers for where its
        ;; start and end should be after the reformatting, so as not
        ;; to depend on whatever front-advance and rear-advance
        ;; properties PG gave it.
        (let* ((inhibit-read-only t)
               (ovl-start (copy-marker (overlay-start ovl) nil))
               (start (save-excursion
                        (goto-char ovl-start)
                        (while (looking-at "[ \t\n]")
                          (forward-char 1))
                        (skip-syntax-backward " ")
                        (unless (bolp)
                          (insert "\n\n"))
                        (point-marker)))
               (end (copy-marker (overlay-end ovl) t))
               ;; Reformatting only changes whitespace (outside of
               ;; the hole numbers, which are inserted below and
               ;; removed again afterwards), so we can locate FOCUS
               ;; afterwards by counting non-whitespace characters.
               ;; (The exception is ASCII versus Unicode spellings of
               ;; tokens like → if "display chars" was changed since
               ;; the command was processed, in which case FOCUS may
               ;; end up slightly misplaced.)
               (focus-count (and focus (how-many "[^ \t\n\r\f]" start focus)))
               (cmd (progn
                      (narya-insert-hole-numbers start end)
                      (buffer-substring-no-properties start end)))
               new-holes)
          ;; Reformat the command.  We don't display its response or
          ;; goals, which have nothing new (at most an "open holes"
          ;; warning), so that they don't replace those of a command
          ;; just processed, such as the hints and new goals of a
          ;; "solve".  Errors are still displayed.
          (proof-shell-invisible-command
           (format "fmt %d := %s" (overlay-get ovl 'instant) cmd) t nil
           'no-response-display 'no-goals-display)
          (if (eq proof-shell-last-output-kind 'error)
              (progn
                (message "Reformatter failed!")
                (when focus
                  (narya-goto-new-hole focus end focus-holes)))
            ;; Delete the existing hole overlays in the region
            (atomic-change-group
              (dolist (h (overlays-in start end))
                (when (overlay-get h 'narya-hole)
                  (narya-delete-hole-overlay h)
                  (setq narya-hole-overlays (delq h narya-hole-overlays))))
              ;; Insert the reformatted version in place of the old version
              (goto-char start)
              (insert narya-pending-reformatted)
              (delete-region (point) end)
              ;; Adjust the PG overlay to be in the right place.
              (move-overlay ovl ovl-start end)
              ;; Create new hole overlays.  Since we're forcing reformatting
              ;; here, we can use the marked version.
              (setq new-holes (narya-create-marked-hole-overlays start end))
              ;; Add an undo action to retract to here
              (narya-add-command-undo ovl)
              (goto-char start)
              (if focus
                  (progn
                    (when (> focus-count 0)
                      (re-search-forward "[^ \t\n\r\f]" end t focus-count))
                    (skip-chars-forward " \t\n\r\f" end)
                    (narya-goto-new-hole (point) end focus-holes))
                (when (> new-holes 0)
                  (narya-next-hole))))))
      (message "No current processed command found."))))

(defun narya-display-chars (arg)
  "Set, unset, or toggle display of unicode characters.
With no prefix argument, toggle display of unicode and ASCII.
With a positive prefix argument, set display to unicode.
With a negative prefix argument, set display to ASCII."
  (interactive "P")
  (proof-shell-invisible-command
   (if arg
       (if (> (prefix-numeric-value arg) 0)
           "display chars := unicode"
         "display chars := ascii")
     "display chars := toggle")))

(defun narya-display-implicits (arg)
  "Set, unset, or toggle display of implicit arguments.
With no prefix argument, toggle display of implicit arguments.
With a positive prefix argument, set display of implicit arguments on.
With a negative prefix argument,set display of implicit arguments off."
  (interactive "P")
  (proof-shell-invisible-command
   (if arg
       (if (> (prefix-numeric-value arg) 0)
           "display implicits := on"
         "display implicits := off")
     "display implicits := toggle")))

(defun narya-display-notations (arg)
  "Set, unset, or toggle display of user notations.
With no prefix argument, toggle display of user notations.
With a positive prefix argument, set display of user notations on.
With a negative prefix argument, set display of user notations off."
  (interactive "P")
  (proof-shell-invisible-command
   (if arg
       (if (> (prefix-numeric-value arg) 0)
           "display notations := on"
         "display notations := off")
     "display notations := toggle")))

(defun narya-display-boundaries-deprecated (arg)
  "Deprecated alias for `narya-display-implicits'.
The separate commands for function and type boundaries have been
merged into a single command for all implicit arguments, bound to
\\[narya-display-implicits]."
  (interactive "P")
  (display-warning
   'narya
   "C-c C-d C-f and C-c C-d C-t are deprecated; use C-c C-d C-i instead")
  (narya-display-implicits arg))

(defun narya-display-unique-keys (arg)
  "Set, unset, or toggle display of unique keys.
With no prefix argument, toggle display of unique keys.
With a positive prefix argument, set display of unique keys on.
With a negative prefix argument, set display of unique keys off."
  (interactive "P")
  (proof-shell-invisible-command
   (if arg
       (if (> (prefix-numeric-value arg) 0)
           "display unique keys := on"
         "display unique keys := off")
     "display unique keys := toggle")))

(defun narya-display-modes (arg)
  "Set, unset, or toggle display of the modes of terms and holes.
With no prefix argument, toggle display of modes.
With a positive prefix argument, set display of modes on.
With a negative prefix argument, set display of modes off."
  (interactive "P")
  (proof-shell-invisible-command
   (if arg
       (if (> (prefix-numeric-value arg) 0)
           "display modes := on"
         "display modes := off")
     "display modes := toggle")))

(defun narya-display-let (arg)
  "Cycle or set the display of local definitions and holes.
With no prefix argument, cycle between displaying them by name, with
their environments, and as their definitions.  With a prefix argument,
prompt for which of these to set."
  (interactive "P")
  (proof-shell-invisible-command
   (concat "display let := "
           (if arg
               (completing-read "Display let: "
                                '("names" "environments" "definitions") nil t)
             "cycle"))))

(defun narya-display-degeneracy-names (num)
  "Set the dimension up to which degeneracies are displayed with names.
NUM is the largest dimension of an iterated reflexivity that is
displayed with iterated names, such as \"refl (refl x)\", rather
than with a superscript."
  (interactive (list (read-number "Maximum dimension: " 1)))
  (proof-shell-invisible-command
   (format "display degeneracy names := %d" num)))

(defun narya-display-variables (vars)
  "Set the default variable names used when displaying terms."
  (interactive "MDefault variables: ")
  (proof-shell-invisible-command
   (concat "display variables := " vars)))

(defvar narya-minibuffer-commands
  '("echo"
    "synth"
    "about"
    "show hole"
    "show holes"
    "display chars ≔ unicode"
    "display chars ≔ ascii"
    "display implicits ≔ on"
    "display implicits ≔ off"
    "display notations ≔ on"
    "display notations ≔ off"
    "display unique keys ≔ on"
    "display unique keys ≔ off"
    "display modes ≔ on"
    "display modes ≔ off"
    "display let ≔ names"
    "display let ≔ environments"
    "display let ≔ definitions"))

(defun narya-minibuffer-cmd (cmd)
  "Wrapper around `proof-minibuffer-cmd' with completion for Narya commands."
  (interactive
   (list (completing-read
          "Command: " narya-minibuffer-commands nil nil
	  (and current-prefix-arg (region-active-p)
	       (concat
                " "
                (replace-regexp-in-string
	         "[ \t\n]+" " "
	         (buffer-substring (region-beginning) (region-end)))))
	  'proof-minibuffer-history nil t)))
  (narya-process-option-block)
  (proof-minibuffer-cmd cmd))

;; Proof General key bindings, with suggested Narya bindings marked
;; C-c C-a --> apply/refine in a hole
;; C-c C-b proof-process-buffer
;; C-c C-c proof-interrupt-process
;; C-c C-d --> display prefix (was proof-tree-external-display-toggle)
;; C-c C-e
;; C-c C-f proof-find-theorems
;; C-c C-g
;; C-c C-h (help)
;; C-c TAB proof-query-identifier
;; C-c C-j --> next goal
;; C-c C-k --> previous goal
;; C-c C-l proof-layout-windows
;; C-c RET proof-goto-point
;; C-c C-n proof-assert-next-command-interactive
;; C-c C-o proof-display-some-buffers
;; C-c C-p proof-prf (show current proof state)
;; C-c C-q --> about/searchabout ("query")
;; C-c C-r proof-retract-buffer
;; C-c C-s proof-toggle-active-scripting
;; C-c C-t proof-ctxt (show current context)
;; C-c C-u proof-undo-last-successful-command
;; C-c C-v proof-minibuffer-cmd
;;         --> narya-minibuffer-cmd (wrapped)
;; C-c C-w pg-response-clear-displays
;; C-c C-x proof-shell-exit
;; C-c C-y --> case split (Y looks like a split)
;; C-c C-z proof-frob-locked-end
;; C-c >   proof-autosend-toggle
;; C-c <
;; C-c {
;; C-c }
;; C-c :   --> synthesize type (: is typing), incl context and goal in a hole
;; C-c ;   --> normalize (echo), incl context and goal in a hole
;; C-c . (also minor modes)
;; C-c , (also minor modes)
;; C-c 0
;; C-c 1
;; C-c 2
;; C-c 3
;; C-c 4
;; C-c 5
;; C-c 6
;; C-c 7
;; C-c 8
;; C-c 9
;; C-c `   proof-next-error
;; C-c C-. proof-goto-end-of-locked
;; C-c C-, --> show current hole if any, focused proof if any
;; C-c C-; not pg-insert-last-output-as-comment, that's useless; same as C-c ;
;; C-c C-: same as C-c :
;; C-c ?   (help)
;; C-c C-? --> show all goals
;; C-c C-SPC --> fill hole

;; For comparison, Agda global bindings
;; C-c C-? show all goals
;; C-c C-b previous goal
;; C-c C-d deduce (synthesize) type
;; C-c C-f next goal
;; C-c C-n compute normal form
;; C-c C-z search definitions in scope

;; For comparison, Agda hole bindings
;; C-c C-, goal type and context
;; C-c C-. goal type and context, plus type of current term
;; C-c C-SPC fill hole
;; C-c C-a automatic proof search
;; C-c C-c case split
;; C-c C-d deduce type of current term
;; C-c C-e context (environment)
;; C-c C-h create helper function
;; C-c C-m normalize and fill
;; C-c C-n normalize current term
;; C-c C-r refine/apply
;; C-c C-t show goal type
;; C-c C-w why in scope

;; Defined by `proof-easy-config' above.
(defvar narya-mode-map)

(keymap-set narya-mode-map "C-c C-SPC" 'narya-solve-hole)
(keymap-set narya-mode-map "C-c C-y" 'narya-split-hole)
(keymap-set narya-mode-map "C-c C-," 'narya-show-hole)
(keymap-set narya-mode-map "C-c C-?" 'narya-show-all-holes)
(keymap-set narya-mode-map "C-c C-j" 'narya-next-hole)
(keymap-set narya-mode-map "C-c C-k" 'narya-previous-hole)
(keymap-set narya-mode-map "C-c ;" 'narya-echo)
(keymap-set narya-mode-map "C-c C-;" 'narya-echo)
(keymap-set narya-mode-map "C-c :" 'narya-synth)
(keymap-set narya-mode-map "C-c C-:" 'narya-synth)
(keymap-set narya-mode-map "C-c C-a" 'narya-about)
(keymap-set narya-mode-map "C-c C-v" 'narya-minibuffer-cmd)
(keymap-set narya-mode-map "C-c C-d C-u" 'narya-display-chars)
(keymap-set narya-mode-map "C-c C-d C-i" 'narya-display-implicits)
(keymap-set narya-mode-map "C-c C-d C-f" 'narya-display-boundaries-deprecated)
(keymap-set narya-mode-map "C-c C-d C-t" 'narya-display-boundaries-deprecated)
(keymap-set narya-mode-map "C-c C-d C-k" 'narya-display-unique-keys)
(keymap-set narya-mode-map "C-c C-d C-n" 'narya-display-notations)
(keymap-set narya-mode-map "C-c C-d C-m" 'narya-display-modes)
(keymap-set narya-mode-map "C-c C-d C-l" 'narya-display-let)
(keymap-set narya-mode-map "C-c C-d C-v" 'narya-display-variables)
(keymap-set narya-mode-map "C-c C-d C-d" 'narya-display-degeneracy-names)
(keymap-set narya-mode-map "C-M-q" 'narya-reformat-command)

(provide 'narya)

;;; narya.el ends here

;; Local Variables:
;; indent-tabs-mode: nil
;; End:
