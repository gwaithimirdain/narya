;;; narya-syntax.el --- Proof General instance for Narya - syntax file  -*- lexical-binding: t -*-

;;; Code:

(require 'cl-lib)
(require 'subr-x)

;; We omit "display", "solve", "split", "show", "undo", and "chdir" because these should NOT appear in source files.
(defconst narya-commands
  "\\_<\\(axiom\\|def\\|echo\\|synth\\|about\\|notation\\|import\\|export\\|quit\\|section\\|option\\|end\\)\\_>")

;; As noted in the PG source, the default function proof-generic-state-preserving-p is not really correct; it thinks that things like "def" are state-preserving.  These are the commands that it makes sense for PG to issue directly to the prover without their being in the file.
(defun narya-state-preserving-p (cmd)
  (string-match "\\`[ \t\n]*\\(echo\\|synth\\|about\\|show\\|display\\)\\_>" cmd))

;; The commands that can appear in a source file but don't create anything that "undo" would remove, so PG mustn't count them when computing how many commands to undo.  This includes the "option" command, which can't be undone at all (see `narya-options' advice on `proof-retract-target').  (Commands like "undo" and "show" can't appear in a source file, since they aren't in `narya-commands'.)  This is matched against the whole text of a command, so it must be anchored to the command's first word; otherwise a command containing e.g. the word "about" in a comment would be ignored.
(defconst narya-ignore-for-undo-count
  "\\`[ \t\n]*\\(echo\\|synth\\|about\\|option\\)\\_>")

;; TODO: Do this for everything else too.
(defun narya-highlight-abstractions (limit)
  "Font-lock search function to find abstractions.
Only finds abstractions with a sequence of variables separated by
whitespace (no comments).  Finds the arguments of a simple match pattern
like \"constr. x y z ↦\", but not variables deeper inside nested or
multiple match patterns.  Unfortunately, also highlights underscores.
Does not handle sequences of abstraction variables broken across lines."
  (when (re-search-forward "[^[:word:][:space:]_'][[:space:]]*\\([[:word:][:space:]_']+\\)\\(↦\\||->\\|⤇\\||=>\\)" limit 'move)
    ;; Move back across the ↦, so it can be the non-word-non-space character that predelimits another abstraction afterwards.
    (backward-char 1)
    t))

(defun narya-next-hole-subdivision (limit)
  "Look for the next hole-ending or subdivision-delimiting sequence.
Skips over nested holes.

Returns nil if it found nothing before the LIMIT.

Returns (t start end) if it found a subdivision-delimiting sequence
from START to END, and moves point to END.

Returns (nil start end) if it found a hole-ending sequence from START to
END, and moves point to END."
  (let ((found nil)
        (nesting 0))
    (while
        (and (setq found (re-search-forward "\\(⁇[[:digit:]]+\\)?\\(¿\\)\\|\\(!\\|\\(ʔ\\)\\)" limit t))
             (progn
               (cond
                ((match-string 2)     ; ¿
                 (setq nesting (+ nesting 1)))
                ((match-string 4)     ; ʔ
                 (setq nesting (- nesting 1))))
               ;; If nesting > 0, we are still inside a nested hole, and we keep going.
               ;; If nesting = -1, we hit the overall ending ʔ, in which case we stop.
               ;; If nesting = 0, we might have hit a top-level !, in which case we stop,
               ;;   or we might have just exited a nested hole, in which case we *don't* stop yet.
               (or (> nesting 0)
                   (and (= nesting 0) (match-string 4))))))
    (if found
        (list (= nesting 0) (match-beginning 3) (match-end 3))
      nil)))

(defun narya-in-hole-p (&optional pos)
  "Whether POS (by default, point) is inside a hole.
More precisely, return the beginning of the outermost such hole."
  ;; Hole delimiters are parentheses in our syntax table, except for
  ;; those ignored by `narya-syntax-propertize'.
  (cl-find-if (lambda (p) (eq (char-after p) ?¿))
              (nth 9 (save-excursion (save-match-data (syntax-ppss pos))))))

(defun narya-propertize-hole (start)
  "Fix the syntax of the hole whose contents begin at START.
Narya doesn't recognize comments, strings, or parentheses inside of
holes, so we make their delimiters into punctuation, except for matched
parentheses.  Return the end of the hole, or nil (doing nothing) if it
is never closed.  Holes can be nested."
  (save-excursion
    (goto-char start)
    (let ((open '(?¿))          ; Currently open delimiters, innermost first
          (open-pos (list (1- start)))  ; and their positions
          (ignore nil))                 ; Positions to make into punctuation
      (while (and open (re-search-forward "[][¿ʔ`\"(){}]" nil t))
        (let ((char (char-before))
              (pos (1- (point))))
          (cl-case char
            ((?¿ ?\( ?\[ ?\{)
             (push char open)
             (push pos open-pos))
            ((?\) ?\] ?\})
             (if (eq (car open) (cl-case char (?\) ?\() (?\] ?\[) (?\} ?\{)))
                 (progn (pop open) (pop open-pos))
               (push pos ignore)))
            (?ʔ
             ;; Any parentheses still open inside this hole are unmatched.
             (while (not (eq (pop open) ?¿))
               (push (pop open-pos) ignore))
             (pop open-pos))
            (t (push pos ignore)))))
      (unless open
        (dolist (pos ignore)
          (put-text-property pos (1+ pos) 'syntax-table '(1)))
        (point)))))

(defun narya-syntax-propertize (start end)
  "Make Emacs parse holes from START to END in the same way as Narya.
For `syntax-propertize-function'.  This way `syntax-ppss', and everything
based on it, doesn't mistake the contents of a hole for comments or
strings.  An unclosed hole is ignored, so that it doesn't affect the
rest of the buffer."
  (goto-char start)
  ;; A hole can extend past END, in which case we have gone there too, and
  ;; `re-search-forward' would signal an error.
  (while (and (< (point) end) (re-search-forward "¿" end t))
    (let ((hole-start (1- (point))))
      (unless (nth 8 (save-excursion (syntax-ppss hole-start)))
        (let ((hole-end (narya-propertize-hole (point))))
          ;; If anything in a hole changes, `syntax-propertize-multiline'
          ;; makes us start again from its beginning.  An unclosed hole
          ;; could be closed by a change anywhere after it.
          (put-text-property hole-start (or hole-end (point-max))
                             'syntax-multiline t)
          (if hole-end
              (goto-char hole-end)
            (put-text-property hole-start (1+ hole-start)
                               'syntax-table '(1))))))))

(defun narya-highlight-holes (limit)
  "Font-lock search function to find holes.
Highlights their starting, ending, and subdivider sequences as
subexpressions 1 and 3 (with 3 sometimes missing), and their interiors
as subexpression 2.  Skips across nested holes, including their
subdivisions, and ignores hole delimiters in comments."
  ;; First find the next hole-beginning or subdivision-delimiting
  ;; sequence, assuming that it is not nested inside any other hole.
  (when (let (found)
          (while (and (setq found (re-search-forward "\\(⁇[[:digit:]]+\\)?¿\\|!" limit t))
                      (nth 4 (save-excursion
                               (save-match-data
                                 (syntax-ppss (match-beginning 0)))))))
          found)
    (let ((start-start (set-marker (make-marker) (match-beginning 0)))
          (start-end (set-marker (make-marker) (match-end 0))))
      ;; Now look for the next hole-ending or subdivision-delimiting
      ;; sequence, skipping over nested holes.
      (let ((data (narya-next-hole-subdivision limit)))
        (if data
            (let ((end-start (set-marker (make-marker) (nth 1 data)))
                  (end-end (set-marker (make-marker) (nth 2 data))))
              (if (nth 0 data)
                  ;; We must have found a top-level !.
                  (progn
                    ;; Back across it so the next search will start there.
                    (goto-char end-start)
                    ;; Highlight the starting sequence, and the intermediate region as default, but not the !.
                    (set-match-data (list start-start end-start
                                          start-start start-end
                                          start-end end-start))
                    ;; Continue searching
                    t)
                ;; We must have found the ending ʔ.  Highlight it too.
                (set-match-data (list start-start end-end
                                      start-start start-end
                                      start-end end-start
                                      end-start end-end))
                ;; Continue searching to find more holes.
                t))
          ;; The hole drops off the end of the fontification region.  Just highlight the start sequence and the intermediate region.
          (set-match-data (list start-start (point-marker)
                                start-start start-end
                                start-end (point-marker)))
          ;; Stop searching, we've found all the holes
          nil)))))

;; Yes, the face names here actually have to be *quoted*, even though the entire list is *also* quoted.  I think font lock expects an expression there that it *evaluates*, and while some of the faces are also variables whose value is the face of the same name, some aren't.  So we ought to quote them all.
;; Many of these regexps are simplistic and will get confused if there are comments interspersed.  They also depend on font-lock-multiline being set to t.
(defconst narya-core-font-lock-keywords
  `(
    ;; Holes with contents
    (narya-highlight-holes
     (1 'font-lock-warning-face)
     (2 'default t)
     (3 'font-lock-warning-face nil t))

    (,narya-commands . 'font-lock-keyword-face)
    ("\\_<\\(Type\\|let\\|rec\\|only\\|lock\\|key\\|in\\|and\\|match\\|return\\|sig\\|data\\|codata\\|Id\\|refl\\|sym\\)\\_>" 1 'font-lock-builtin-face)

    ;; Constants being defined.
    ("\\_<\\(axiom\\|def\\|and\\)[[:space:]\n]+\\([[:word:]_.']+\\)\\_>" 2 'font-lock-function-name-face)

    ;; Fields/methods
    ("\\_<\\.[[:word:]_.']+\\_>" . 'font-lock-property-name-face)
    ;; Field names in sig definitions.
    ("\\(\\_<sig[[:space:]\n]*(\\|,\\)[[:space:]\n]*\\([[:word:]_.']+\\)[[:space:]\n]*:" 2 'font-lock-property-name-face)
    ;; Field names in tuples.
    ("[(,][[:space:]\n]*\\([[:word:]_.']+\\)[[:space:]]*\\(≔\\|:=\\)" 1 'font-lock-property-name-face)

    ;; Constructors
    ("\\_<\\([[:word:]_.']+\\.\\)\\_>" . 'font-lock-constant-face)
    ("\\_<\\([[:digit:]]+\\)\\_>" . 'font-lock-number-face) ; these are really like constructors.
    ("\\_<\\([[:digit:]][[:digit:].]+[[:digit:]]\\)\\_>" . 'font-lock-number-face) ; decimal numbers

    ;; Variables bound by let-bindings
    ("\\_<\\(let[[:space:]\n]+rec\\|let\\(?:⁽[^⁾]*⁾\\|\\^\\^([^)]*)\\)?[[:space:]\n]+only\\|let\\|and\\)[[:space:]\n]+\\([[:word:]_']+\\)\\_>" 2 'font-lock-variable-name-face)
    ;; Variables bound by abstractions
    (narya-highlight-abstractions 1 'font-lock-variable-name-face)
    ;; Self variables in codata declarations.
    ("[[|][[:space:]\n]*\\([[:word:]_']+\\)[[:space:]\n]*\\(↦\\||->\\)" 1 'font-lock-variable-name-face)
    ;; Variables bound in telescopes (parameters or dependent-function arguments)
    ("([[:space:]\n]*\\([[:word:]_'[:space:]\n]+\\):" 1 'font-lock-variable-name-face)

    ;; Symbols
    ("[][(){}]" . 'font-lock-bracket-face)
    ("[→↦⤇≔~@#$%&*/=+\\|,<>:;-]" . 'font-lock-operator-face)

    ;; Holes without contents
    ("\\?" 0 'font-lock-warning-face)

    ;; "keywords" used only in import statements.  We put them last so they don't prevent other things.
    ("\\_<\\(all\\|id\\|none\\|only\\|except\\|renaming\\|seq\\|union\\)\\_>" . 'font-lock-builtin-face)
    )
  "Narya core language font-lock keywords")

(defconst narya-script-font-lock-keywords
  (append narya-core-font-lock-keywords))

(defconst narya-mode-syntax-table-entries
  (append
   ;; By default, everything can be part of a word.
   `((128 . ,(max-char)) "w")
   ;; Comments.  This is kind of black magic to deal with both block and line comments.
   '(?\` "< 23b")
   '(?\n "> b")
   '(?\{ "(}1nb")
   '(?\} "){4nb")
   ;; Whitespace
   '(?  " ")
   '(?\t " ")
   ;; Symbol constituents, which for Narya means things that can appear in identifiers like "namespace.function" or "x.01" or "long_function_name" or "f''", but which are not part of "words".  Thus an identifier can consist of multiple "words" which are moved through separately by commands like forwards-word.  That means that we can't use \< and \> in regexps to detect the beginning or end of identifiers; we have to use \_< and \_> instead.
   '(?. "_")
   '(?_ "_")
   '(?' "_")
   ;; Parentheses
   '(?\( "(")
   '(?\[ "(")
   '(?\) ")")
   '(?\] ")")
   ;; Hole delimiters are treated as parenthesis-like
   '(?¿ "(")
   '(?ʔ ")")
   ;; Quotes
   '(?\" "\"")
   ;; Punctuation: characters that can appear in operators (and hence mark the beginning or end of a symbol).
   '(?~ ".")
   '(?@ ".")
   '(?# ".")
   '(?$ ".")
   '(?% ".")
   '(?& ".")
   '(?* ".")
   '(?/ ".")
   '(?= ".")
   '(?+ ".")
   '(?\ ".")
   '(?| ".")
   '(?, ".")
   '(?< ".")
   '(?> ".")
   '(?: ".")
   '(?\;  ".")
   '(?- ".")
   ;; Single-character operators are also punctuation
   '(?≔ ".")
   '(?⩴ ".")
   '(?→ ".")
   '(?↦ ".")
   '(?⤇ ".")
   '(?… ".")
   '(?⩲ ".")
   ;; As are hole characters
   '(?! ".")
   '(?\? ".")
   '(?⁇ ".")
   ))

(defvar narya-mode-syntax-table-for-terms
  (let ((table (make-syntax-table))
        (entries narya-mode-syntax-table-entries))
    (while entries
      (modify-syntax-entry (pop entries) (pop entries) table))
    table)
  "A syntax table built from `narya-mode-syntax-table-entries'.
Used for examining Narya terms in temporary buffers, which are not in
Narya mode and hence don't have its syntax table.")

(defconst narya-superscript-regexp
  (concat
   "\\(?:"
   ;; A unicode superscript: superscript letters, digits, and minus
   ;; signs between superscript parentheses.
   "⁽[⁰¹²³⁴⁵⁶⁷⁸⁹ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖ𐞥ʳˢᵗᵘᵛʷˣʸᶻ⁻]+⁾"
   "\\|"
   ;; An ASCII superscript: the same, un-superscripted, between
   ;; ordinary parentheses after a double caret.
   "\\^\\^([0-9a-z-]+)"
   "\\)")
  "Regexp matching one superscript degeneracy operator.")

(defconst narya-atomic-term-regexp
  (concat
   ;; An identifier is a maximal run of characters that are not
   ;; whitespace, comment-starters, hole characters, ASCII symbols, or
   ;; single-character operators (including the superscript
   ;; parentheses).  Dots are allowed, since they only separate the
   ;; pieces of an identifier (or mark a constructor or a field).
   "\\`[^][(){}~!@#$%&*/=+|,<>:;^`?⁇¿ʔ↦⤇→⇒≔⩴⩲…⁽⁾ \t\n\r"
   ;; Unicode tag characters are special too.
   (string #xE0020) "-" (string #xE007F)
   "-]+"
   ;; The identifier can be followed by superscript degeneracies, which
   ;; bind tighter than application.
   narya-superscript-regexp "*"
   "\\'")
  "Regexp matching a Narya term that consists of a single identifier.
The identifier can be decorated with superscript degeneracies, which
bind tighter than application.  Such a term never needs to be
parenthesized to be used as an argument.  This is an approximation of the
Narya lexer, which is what decides where one identifier ends and the next
token begins.")

(defconst narya-superscripts-regexp
  (concat "\\`" narya-superscript-regexp "*\\'")
  "Regexp matching a possibly-empty string of superscript degeneracies.")

(defun narya-delimited-term-p (term)
  "Whether TERM is entirely enclosed in one matching pair of brackets.
The brackets can be parentheses, square brackets, or curly braces, and
can be followed by superscript degeneracies."
  (and (string-match-p "\\`[[({]" term)
       (with-temp-buffer
         (set-syntax-table narya-mode-syntax-table-for-terms)
         (insert term)
         (let ((end (ignore-errors (scan-sexps (point-min) 1))))
           (and end
                ;; Buffer positions are one more than string indices.
                (string-match-p narya-superscripts-regexp
                                (substring term (1- end))))))))

(defun narya-term-needs-parentheses-p (term)
  "Whether TERM must be parenthesized to be used as an argument.
This is a pure-elisp approximation of what Narya itself would say: we
answer no if TERM is a single identifier, or if it is already enclosed in
a matching pair of parentheses, brackets, or braces, and yes otherwise.
Thus we may parenthesize a term unnecessarily, but the result should
always be correct."
  (let ((term (string-trim term)))
    (not (or (string-match-p narya-atomic-term-regexp term)
             (narya-delimited-term-p term)))))

(defun narya-ends-in-line-comment-p (term)
  "Whether TERM ends inside a line comment.
If so, anything put after it on the same line would be commented out."
  (with-temp-buffer
    (set-syntax-table narya-mode-syntax-table-for-terms)
    (insert term)
    ;; Block comments are nestable, so for them this is a number.
    (eq t (nth 4 (parse-partial-sexp (point-min) (point-max))))))

(defun narya-terminate-line-comment (term)
  "Add a newline to TERM if it ends inside a line comment."
  (if (narya-ends-in-line-comment-p term)
      (concat term "\n")
    term))

(defun narya-parenthesize-term (term)
  "Parenthesize TERM if necessary for it to be used as an argument."
  (let ((term (string-trim term)))
    (if (narya-term-needs-parentheses-p term)
        (concat "(" (narya-terminate-line-comment term) ")")
      term)))

(provide 'narya-syntax)

;;; narya-syntax.el ends here

;; Local Variables:
;; indent-tabs-mode: nil
;; End:
