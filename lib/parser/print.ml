open Bwd
open Core
open Reporter
open PPrint
open Notation

let must_start_with tok obs =
  match obs with
  | Token (tok', _) :: _ when tok = tok' -> obs
  | _ -> Token (tok, ([], None)) :: obs

(* Print a variable, with underscore for unnamed variables. *)
let pp_var : string option -> document = function
  | Some x -> utf8string x
  | None -> Token.pp Underscore

(* Print constructors and fields *)
let pp_constr (c : string) (p : string list) : document = Token.pp (Constr (c, p))

let pp_field (c : string) (p : string list) : document =
  char '.'
  ^^ utf8string c
  ^^
  if List.is_empty p then empty
  else if List.fold_right (fun s m -> max (String.length s) m) p 0 > 1 then
    char '.' ^^ concat_map (fun p -> char '.' ^^ utf8string p) p
  else char '.' ^^ concat_map utf8string p

let pp_space (space : space) : document =
  match space with
  | `None -> empty
  | `Cut -> break 0
  | `Break -> break 1
  | `Nobreak -> blank 1
  | `Hard -> hardline

(* Like PPrint.lines, but also excludes the indentation after each newline from the substrings. *)
let unindented_lines str =
  let rec go start =
    if start >= String.length str then [ empty ]
    else
      let pos = ref start in
      while !pos < String.length str && str.[!pos] <> '\n' do
        pos := !pos + 1
      done;
      let len = !pos - start in
      if !pos >= String.length str then [ substring str start len ]
      else (
        pos := !pos + 1;
        while !pos < String.length str && (str.[!pos] = ' ' || str.[!pos] = '\t') do
          pos := !pos + 1
        done;
        substring str start len :: go !pos) in
  go 0

(* Print the comments and newlines following a token, except if there is exactly one newline in which case do not print it.  (Single newlines entered by the user are not respected, but are reformatted.)  If this would not resulting in printing anything, instead print the supplied space.  Moreover, if there *is* whitespace printed and the supplied space would allow a linebreak, ensure that what is printed also at least allows a linebreak. *)
let pp_ws ?(space_before_starting_comment = 1) (space : space) (ws : Whitespace.t list) : document =
  let rec pp (ws : Whitespace.t list) (any_hardlines : bool) : document =
    match ws with
    | [] -> empty
    | [ `Newlines n ] -> repeat n hardline
    | [ `Line str ] -> char '`' ^^ utf8string str ^^ hardline
    | [ `Block str ] ->
        let ls = unindented_lines str in
        let ending =
          match space with
          | (`Cut | `Break) when not any_hardlines -> break 1
          | `Hard when not any_hardlines -> hardline
          | _ -> blank 1 in
        string "{`" ^^ separate hardline ls ^^ string "`}" ^^ ending
    | `Newlines n :: ws -> repeat n hardline ^^ pp ws true
    | `Line str :: ws -> char '`' ^^ utf8string str ^^ hardline ^^ pp ws true
    | `Block str :: ws ->
        let ls = unindented_lines str in
        string "{`"
        ^^ separate hardline ls
        ^^ string "`}"
        ^^ blank 1
        ^^ pp ws (any_hardlines || List.length ls > 1) in
  if Whitespace.is_trivial ws then pp_space space
  else
    match ws with
    | `Newlines n :: ws -> repeat n hardline ^^ pp ws true
    | _ -> blank space_before_starting_comment ^^ pp ws false

(* Whether pp_ws will end its output with a forced newline.  This must mirror the cases of pp_ws above; it assumes the caller's space isn't `Hard, which is the only one that forces a newline on its own.  A caller that follows pp_ws by something supplying its own linebreak (such as a `Nontrivial case-tree body) has to suppress that break when this is true, since otherwise the two newlines would combine into a blank line — which, being re-parsed as a blank line, would grow by one more line on every reformatting. *)
let ws_ends_hard (ws : Whitespace.t list) : bool =
  match ws with
  | [] -> false
  | [ `Newlines n ] -> n >= 2
  | _ ->
      let rec go hard = function
        | [] -> hard
        (* A comment is followed by a hardline only in the case of a line comment. *)
        | `Block _ :: ws -> go false ws
        | `Line _ :: ws -> go true ws
        | `Newlines n :: ws -> go (hard || n > 0) ws in
      go false ws

(* We print an application spine, possibly containing field/method calls, with possible linebreaks as
     f a b c
         d e
       .meth1 f g h
         i j k
       .meth2 l m n
         o p q
   Except that, if there are no method calls, the first spine of applications is only indented by 2 (this is implemented by pp_term below), and others listed below as we implement them.
   Accordingly, this function returns a list of lists, broken at field applications.  For the above example it would return
   [ [f; a; b; c; d; e]; [.meth1; f; g; h; i; j; k]; [.meth2; l; m; n; o; p; q] ]. *)
let get_spine : type lt ls rt rs.
    (lt, ls, rt, rs) parse Asai.Range.located -> wrapped_parse list list =
 fun tm ->
  let rec go : type lt ls rt rs.
      (lt, ls, rt, rs) parse Asai.Range.located ->
      wrapped_parse list ->
      wrapped_parse list list ->
      wrapped_parse list list =
   fun tm nonfields spines ->
    match tm.value with
    | App { fn; arg = { value = Field _; _ } as arg; _ } ->
        go fn [] ((Wrap arg :: nonfields) :: spines)
    | App { fn; arg; _ } -> go fn (Wrap arg :: nonfields) spines
    | _ -> (Wrap tm :: nonfields) :: spines in
  match go tm [] [] with
  (* If there is only one method call and it is either not preceded by any arguments or does not have any arguments of its own, it goes on the same line flowed with the arguments. *)
  | [ [ fn ]; meth1 ] -> [ fn :: meth1 ]
  | [ fnargs; [ meth1 ] ] -> [ fnargs @ [ meth1 ] ]
  (* If there are only method calls, they all go on the same line flowed together. *)
  | meths when List.for_all (fun l -> List.length l = 1) meths -> [ List.concat meths ]
  | other -> other

(* Print a parse tree as a term.  Return the whitespace at the end instead of printing it, so the caller can exclude it from any surrounding groups and decide whether to add an additional break. *)
let rec pp_term : type lt ls rt rs.
    (lt, ls, rt, rs) parse Asai.Range.located -> document * Whitespace.t list =
 fun tm ->
  match tm.value with
  | Notn (n, d) -> (
      (* If a notation can be printed as a term, do that. *)
      match print_term n with
      | Some printer -> printer (args d)
      | None ->
          (* If a notation can only be printed as a case tree, we have to start a new "potential as kinetic" case tree that is aligned to the current column and grouped.  We do that here because while in case state, case trees do not align; indentations increase only a bit at a time from the left margin per nesting, and in general the whole case tree has breaks or not at all (with possible exceptions).  Moreover, the intendation increase is set outside each case-tree notation, i.e. each notation sets the increased indentation for its children. *)
          let intro, doc, ws = (print_case n <|> Anomaly "missing print_case") `Trivial (args d) in
          (align (intro ^^ doc), ws))
  | App _ ->
      (* Narrow spacing removes the default spaces before function arguments, but not before field projections. *)
      let sep =
        match Display.spacing () with
        | `Wide -> `Break
        | `Narrow -> `None in
      (* We allow the entire spine to appear on one line, but if it doesn't fit, we insist on breaking it before *every* method call, by concatenating all the method calls rather than 'flow'ing them, in a single group.  We separate them by the last whitespace in each line, returning the whitespace that ends the final one. *)
      let spine = get_spine tm in
      let doc, ws, _ =
        List.fold_left
          (fun (outer, prews, first) xs ->
            let line, postws =
              (* In each sublist of get_spine (that is, each method call), we combine the arguments as in PPrint.flow, except with the "separators" being the variable whitespace (or 'sep' space). *)
              List.fold_left
                (fun (inner, prews) (Wrap x) ->
                  let px, wx = pp_term x in
                  (inner ^^ group (optional (pp_ws sep) prews ^^ px), Some wx))
                (empty, None) xs in
            ( outer ^^ optional (pp_ws `Break) prews ^^ hang (if first then 4 else 2) (group line),
              postws,
              false ))
          (empty, None, List.length spine > 1)
          spine in
      (group doc, ws <|> Anomaly "missing ws in pp_term")
  | Placeholder w -> (Token.pp Underscore, w)
  | Ident (x, w) -> (separate_map (char '.') utf8string x, w)
  | Constr (c, p, w) -> (pp_constr c p, w)
  | Field (f, p, w) -> (pp_field f p, w)
  | Key (parts, w) -> (utf8string ("#" ^ String.concat "." parts.value), w)
  | Superscript (Some x, s, w) ->
      let px, wx = pp_term x in
      (px ^^ pp_ws `None wx ^^ pp_superscript s, w)
  | Superscript (None, s, w) -> (pp_superscript s, w)
  | Hole { num; ws; contents; _ } ->
      ( (match Display.holes () with
        | `With_number ->
            utf8string ("⁇" ^ string_of_int !num)
            ^^ Option.fold ~some:utf8string ~none:(utf8string "¿ʔ") contents
        (* A hole parsed with contents keeps them, so that reformatting doesn't discard them. *)
        | `Without_number -> utf8string (Option.value ~default:"?" contents)),
        ws )

(* A notice following a displayed term that was too large, and was truncated (see Readback.budgeted). *)
and pp_truncated truncated =
  if truncated then
    let size = Option.fold ~none:"∞" ~some:string_of_int (Display.size ()) in
    break 1 ^^ utf8string ("(truncated: larger than display size " ^ size ^ ")")
  else empty

and pp_superscript str =
  match Display.chars () with
  | `Unicode ->
      utf8string (Token.super_lparen_string ^ Token.to_super str.value ^ Token.super_rparen_string)
  | `ASCII -> utf8string ("^^(" ^ str.value ^ ")")

(* Print a parse tree as a case tree.  Return the "intro" separately so that it can be grouped with any introductory code from a "def" or "let" so that the primary linebreaks are the case tree ones.  Deals with whitespace like pp_term; the whitespace that ends the intro goes into the main doc (including an allowed break).  The intro doesn't need to start with a break.

   A `Nontrivial body that isn't itself a case-tree notation begins with a break of its own.  But that should be suppressed when the caller has already printed a forced newline just before it because of ending whitespace, otherwise the body would be preceded by a spurious blank line; thus the caller must supply the whitespace that was just printed as the argument of [`Nontrivial].  Note that this whitespace is not printed *by* [pp_case], only inspected. *)
let pp_case : type lt ls rt rs.
    [ `Trivial | `Nontrivial of Whitespace.t list ] ->
    (lt, ls, rt, rs) parse Asai.Range.located ->
    PPrint.document * document * Whitespace.t list =
 fun triv tm ->
  match
    match tm.value with
    | Notn (n, d) -> (
        (* If a notation can be printed as a case tree, do that. *)
        match print_case n with
        | Some printer -> Either.Left (printer triv (args d))
        | None ->
            Either.Right ((print_term n <|> Anomaly ("missing print_term for " ^ name n)) (args d)))
    | _ -> Either.Right (pp_term tm)
  with
  | Left result -> result
  | Right (doc, ws) -> (
      match triv with
      | `Trivial -> (empty, hang 2 doc, ws)
      | `Nontrivial prews when ws_ends_hard prews -> (empty, hang 2 doc, ws)
      | `Nontrivial _ -> (empty, group (nest 2 (break 0 ^^ hang 2 doc)), ws))

let pp_complete_term : wrapped_parse -> space -> document =
 fun (Wrap tm) space ->
  let doc, ws = pp_term tm in
  doc ^^ pp_ws space ws

type printed_entry = {
  var : string;
  modality : string list;
  renamed : bool;
  hidden : bool;
  lock : string list;
  tm : wrapped_parse option;
  ty : wrapped_parse;
}

let rec pp_ctx (ctx : printed_entry Bwd.t) : document =
  match ctx with
  | Emp -> empty
  | Snoc (ctx, { var = x; modality; renamed; hidden; lock; tm; ty = Wrap ty }) ->
      let ptm, wtm =
        match tm with
        | Some (Wrap tm) ->
            let doc, ws = pp_term tm in
            (Token.pp Coloneq ^^ blank 1 ^^ group (hang 2 doc), pp_ws `Break ws)
        | None -> (empty, empty) in
      let pty, wty = pp_term ty in
      (* The break before the colon belongs to a group containing the whole definition and type, so that if they don't all fit on one line the type starts on a new line, rather than following the last line of a broken definition.  The definition and the type are grouped separately inside it. *)
      pp_ctx ctx
      ^^ hardline
      ^^ pp_var (Some x)
      ^^ blank 1
      ^^ group
           (ptm
           ^^ nest 2
                (wtm
                ^^ Token.pp Colon
                ^^ (match modality with
                  | [] -> empty
                  | [ m ] -> utf8string m ^^ Token.pp (Op "|")
                  | _ ->
                      blank 1
                      ^^ separate_map (blank 1) utf8string modality
                      ^^ blank 1
                      ^^ Token.pp (Op "|"))
                ^^ blank 1
                ^^ align
                     (match (hidden, renamed) with
                     | true, false -> group (pty ^^ pp_ws `Break wty ^^ string "(hidden by lock)")
                     | true, true ->
                         group (pty ^^ pp_ws `Break wty ^^ string "(hidden by lock, not in scope)")
                     | false, true -> group (pty ^^ pp_ws `Break wty ^^ string "(not in scope)")
                     | false, false -> (
                         match lock with
                         | [] -> group (pty ^^ pp_ws `None wty)
                         | _ :: _ ->
                             group
                               (pty
                               ^^ pp_ws `Break wty
                               ^^ utf8string "(locked: "
                               ^^ separate_map (blank 1) utf8string lock
                               ^^ utf8string ")")))))

(* If modes are being displayed, an additional line showing a mode, to be put after a type. *)
let pp_mode (mode : 'mode Modal.Mode.t) : document =
  match Display.modes () with
  | `Show -> hardline ^^ char '@' ^^ blank 1 ^^ utf8string (Modal.Mode.name mode)
  | `Hide -> empty

let pp_hole ctx ty mode =
  pp_ctx ctx
  ^^ hardline
  ^^ repeat 70 (char '-')
  ^^ hardline
  ^^ pp_complete_term ty `None
  ^^ nest 2 (pp_mode mode)
