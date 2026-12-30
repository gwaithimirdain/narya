open Bwd
open Bwd.Infix
open Dim
open Modal
open Util
open Perhaps
open List_extra
open Core
open Origin
open Readback
open Notation
open Postprocess
open Unparse
open Modalities
open Print
open Reporter
open User
open Modifier
open Printable
module Trie = Yuujinchou.Trie
module TermParse = Parse
open Asai.Range

type _ Effect.t += Chdir : string -> string Effect.t

(* An argument of the head in the definition of a notation: a variable of its pattern, or an abstraction "(x y ↦ b)" of one over others.  We remember the whitespace after each token, for reformatting. *)
type notation_arg =
  | Notn_arg of string * Whitespace.t list
  | Notn_abs of {
      wslparen : Whitespace.t list;
      binders : (string * Whitespace.t list) list;
      wsmapsto : Whitespace.t list;
      body : string * Whitespace.t list;
      wsrparen : Whitespace.t list;
    }

type def = {
  wsdef : Whitespace.t list;
  name : Trie.path;
  loc : Asai.Range.t option;
  wsname : Whitespace.t list;
  parameters : some Parameter.t list;
  ty : (Whitespace.t list * wrapped_parse) option;
  wscoloneq : Whitespace.t list;
  tm : wrapped_parse;
}

module Command = struct
  type t =
    | Axiom of {
        wsaxiom : Whitespace.t list;
        name : Trie.path;
        loc : Asai.Range.t option;
        wsname : Whitespace.t list;
        parameters : some Parameter.t list;
        wscolon : Whitespace.t list;
        ty : wrapped_parse;
      }
    | Def of def list
    (* "synth", "echo", and "about" are almost the same command, so we implement them as one, distinguished by a "mode". *)
    | Echo of {
        wsecho : Whitespace.t list;
        number : int option;
        wsin : Whitespace.t list;
        wsnumber : Whitespace.t list;
        tm : wrapped_parse;
        mode : [ `Synth | `Echo | `About ];
      }
    | Notation : {
        fixity : ('left, 'tight, 'right) fixity;
        wsnotation : Whitespace.t list;
        wslparen : Whitespace.t list;
        wstight : Whitespace.t list; (* Empty for outfix *)
        wsellipsis : Whitespace.t list; (* Empty for non-associative *)
        loc : Asai.Range.t option;
        wsrparen : Whitespace.t list;
        pattern : ('left, 'right) User.Pattern.t;
        wscoloneq : Whitespace.t list;
        head : [ `Constr of string | `Constant of Trie.path ];
        wshead : Whitespace.t list;
        args : notation_arg list;
      }
        -> t
    | Import of {
        wsimport : Whitespace.t list;
        export : bool;
        origin : [ `File of string | `Path of Trie.path ];
        wsorigin : Whitespace.t list;
        op : (Whitespace.t list * modifier) option;
      }
    | Chdir of { wschdir : Whitespace.t list; dir : string; wsdir : Whitespace.t list }
    | Solve of {
        wssolve : Whitespace.t list;
        number : int;
        wsnumber : Whitespace.t list;
        column : int;
        wscolumn : Whitespace.t list;
        coloneqloc : Asai.Range.t;
        wscoloneq : Whitespace.t list;
        mutable tm : wrapped_parse;
        mutable parenthesized : bool;
      }
    | Split of {
        wssplit : Whitespace.t list;
        number : int;
        wsnumber : Whitespace.t list;
        wscoloneq : Whitespace.t list;
        (* The whitespace is for the commas.  The first one is ignored. *)
        tms : (Whitespace.t list * wrapped_parse) list;
        mutable printed_term : PPrint.document;
      }
    (* Show and Undo don't get reformatted (see pp_command, below), so there's no need to store whitespace in them, but we do it anyway for completeness. *)
    | Show of {
        wsshow : Whitespace.t list;
        what : [ `Hole of Whitespace.t list * int | `Holes ];
        wswhat : Whitespace.t list;
      }
    | Display of {
        wsdisplay : Whitespace.t list;
        wscoloneq : Whitespace.t list;
        what :
          [ `Chars of Whitespace.t list * Display.chars Display.toggle * Whitespace.t list
          | `Implicits of Whitespace.t list * Display.show Display.toggle * Whitespace.t list
          | `Notations of Whitespace.t list * Display.show Display.toggle * Whitespace.t list
          | `Modes of Whitespace.t list * Display.show Display.toggle * Whitespace.t list
          | `Lets of Whitespace.t list * [ `Set of Display.lets | `Cycle ] * Whitespace.t list
          | `Unique_keys of
            Whitespace.t list * Whitespace.t list * Display.show Display.toggle * Whitespace.t list
          | `Degeneracy_names of Whitespace.t list * Whitespace.t list * int * Whitespace.t list
          | `Size of Whitespace.t list * int option * Whitespace.t list
          | (* Each variable name is paired with the whitespace of the comma preceding it (empty for the first one) and the whitespace following it. *)
            `Variables of Whitespace.t list * (Whitespace.t list * string * Whitespace.t list) list
          ];
      }
    (* An "option" command sets the type theory (see Core.Options), as a list of settings joined by "and", such as "option parametric p ≔ 2 and modal ≔ spatial".  There can be only one, and unlike a "display" command, it can only appear at the very beginning of a file, before any command that checks anything, since the internal design doesn't allow the type theory to change partway through a run. *)
    | Option of {
        loc : Asai.Range.t;
        wsoption : Whitespace.t list;
        first : option_setting located;
        (* The other settings, each with the whitespace following the "and" that introduces it. *)
        rest : (Whitespace.t list * option_setting located) list;
      }
    | Undo of { wsundo : Whitespace.t list; count : int; wscount : Whitespace.t list }
    | Section of {
        wssection : Whitespace.t list;
        prefix : string list;
        wsprefix : Whitespace.t list;
        wscoloneq : Whitespace.t list;
      }
    | Fmt of {
        wsfmt : Whitespace.t list;
        instant : Instant.t;
        wsinstant : Whitespace.t list;
        wscoloneq : Whitespace.t list;
        cmd : t;
      }
    | End of { wsend : Whitespace.t list }
    | Quit of Whitespace.t list
    | Bof of Whitespace.t list
    | Eof

  (* The arguments of a setting in an "option" command. *)
  and option_setting =
    (* A direction of parametricity: "parametric p (rel, Br) ≔ 2 (external)".  The letter naming the direction comes first, followed by its reflexivity names if any; the arity comes after the ≔, followed by any flags. *)
    | Parametric of {
        wsparametric : Whitespace.t list;
        letter : string located;
        wsletter : Whitespace.t list;
        names : option_parens option;
        wscoloneq : Whitespace.t list;
        arity : string located;
        wsarity : Whitespace.t list;
        flags : option_parens option;
      }
    (* A mode theory: "modal ≔ adjunction (modes ≔ Type Disc, modalities ≔ tri box)".  The name of the theory, which can be several words, comes first, followed by any renaming of its modes, modalities, and cells. *)
    | Modal of {
        wsmodal : Whitespace.t list;
        wscoloneq : Whitespace.t list;
        theory : (string * Whitespace.t list) list located;
        fields : option_parens option;
      }
    (* Abbreviations *)
    | Dtt of { wsdtt : Whitespace.t list }
    | Guarded of { wsguarded : Whitespace.t list }

  (* A parenthesized comma-separated list of clauses, such as "(rel, Br)" or "(modes ≔ Type Disc, modalities ≔ tri box)". *)
  and option_parens = {
    wslparen : Whitespace.t list;
    clauses : option_clause located list;
    wsrparen : Whitespace.t list;
  }

  (* One clause of such a list: either a bare list of words, or, like a field of a labeled tuple, a label followed by a ≔ and then words.  Each word is stored with the whitespace that followed it, and the clause with the whitespace that followed the comma introducing it (empty for the first clause). *)
  and option_clause = {
    wscomma : Whitespace.t list;
    label : option_label option;
    words : (string located * Whitespace.t list) list;
  }

  (* The label of a clause consists of words, which can be followed by a modality qualified by its source and target modes, as in "transparent (♭ : Type → Type)". *)
  and option_label = {
    label_words : (string located * Whitespace.t list) list;
    qualified : option_qualified option;
    wscoloneq : Whitespace.t list;
  }

  and option_qualified = {
    wslparenq : Whitespace.t list;
    modality : string located * Whitespace.t list;
    wscolon : Whitespace.t list;
    src : string located * Whitespace.t list;
    wsarrow : Whitespace.t list;
    tgt : string located * Whitespace.t list;
    wsrparenq : Whitespace.t list;
  }
end

include Command

(* Interpret the name and arguments of a setting of an "option" command as the packages of options it specifies (see Core.Options.setting).  Parametricity must be specified before modal type theory, so that the direction letter is present to be indicated for discreteness. *)
let interpret_option (o : Options.t) (args : option_setting located) : Options.t =
  let args = args.value in
  let invalid loc msg =
    let what =
      match args with
      | Parametric _ -> "parametric"
      | Modal _ -> "modal"
      | Dtt _ -> "dtt"
      | Guarded _ -> "guarded" in
    fatal ?loc (Invalid_option (what, msg)) in
  (* An unlabeled parenthesized list, such as the reflexivity names "(rel, Br)": for interpretation we need only one word in each clause. *)
  let parens_words = function
    | Some (p : option_parens) ->
        List.map
          (fun (c : option_clause located) ->
            match (c.value.label, c.value.words) with
            | None, [ (w, _) ] -> w
            | _ -> invalid c.loc "expected a comma-separated list of words")
          p.clauses
    | None -> [] in
  match args with
  | Parametric { letter; names; arity; flags; _ } ->
      (* Each "parametric" setting adds a direction of parametricity to higher observational type theory, which is always present.  The arity and the letter are both required by the syntax, with no defaults, because they are properties of the direction; there would be nothing sensible for them to default to.  The reflexivity names, by contrast, may reasonably be left out, in which case the direction has none: there is no default set to fall back on, since names like refl/Id/ap belong to the direction of higher observational type theory. *)
      if String.length letter.value <> 1 || letter.value.[0] < 'a' || letter.value.[0] > 'z' then
        invalid letter.loc "the letter of a direction must be a single lowercase letter";
      let c = letter.value.[0] in
      if c = Options.hott_letter then
        invalid letter.loc
          (Printf.sprintf "direction %c is that of higher observational type theory" c);
      if List.exists (fun (d : Options.direction) -> d.letter = c) o.directions then
        invalid letter.loc (Printf.sprintf "duplicate direction %c" c);
      let arity =
        match int_of_string_opt arity.value with
        | Some n -> n
        | None -> invalid arity.loc (Printf.sprintf "arity '%s' is not a number" arity.value) in
      let internal =
        List.fold_left
          (fun _ w ->
            match w.value with
            | "internal" -> true
            | "external" -> false
            | _ -> invalid w.loc (Printf.sprintf "unknown flag '%s'" w.value))
          true (parens_words flags) in
      let names = List.map (fun (x : _ located) -> x.value) (parens_words names) in
      Options.add_direction o { letter = c; names; arity; internal }
  | Modal { theory; fields; _ } ->
      (* The name of the mode theory comes first; the labeled clauses that may follow it say which directions of parametricity it is discrete for, and rename its modes, modalities, and cells. *)
      let modes = ref [] and modalities = ref [] and modalcells = ref [] in
      let discrete = ref None in
      (* Unlike the other clauses, a "transparent" clause names the generating modality it applies to, and there can be one for each of them. *)
      let transparencies = ref [] in
      let add_transparency (c : option_clause located) (m : Options.Modality.gen_name) xs =
        (* An unqualified name applies to all the modalities with that name, so it overlaps with any qualified version of itself. *)
        let overlaps ((n : Options.Modality.gen_name), _) =
          n.name = m.name && (n.modes = m.modes || n.modes = None || m.modes = None) in
        if List.exists overlaps !transparencies then
          invalid c.loc
            (Printf.sprintf "duplicate transparency for modality '%s'"
               (Options.Modality.string_of_gen_name m));
        match xs with
        | [ x ] -> (
            match Options.Modality.transparency_of_string x.value with
            | Some t -> transparencies := (m, t) :: !transparencies
            | None -> invalid x.loc (Printf.sprintf "unknown transparency '%s'" x.value))
        | _ ->
            invalid c.loc
              "unknown or missing transparency: must be none, singleton, nonrecursive, finitary, or any"
      in
      List.iter
        (fun (c : option_clause located) ->
          let xs = List.map fst c.value.words in
          match c.value.label with
          | None -> invalid c.loc "expected a labeled clause, as in '(modes ≔ Type Disc)'"
          | Some { label_words; qualified; _ } -> (
              let qualified =
                Option.map
                  (fun { modality = m, _; src = src, _; tgt = tgt, _; _ } :
                       Options.Modality.gen_name ->
                    { name = m.value; modes = Some (src.value, tgt.value) })
                  qualified in
              match (List.map (fun (w, _) -> w.value) label_words, qualified) with
              | [ "discrete" ], None -> discrete := Some (c.loc, xs)
              | [ "modes" ], None -> modes := xs
              | [ "modalities" ], None -> modalities := xs
              | [ "modalcells" ], None -> modalcells := xs
              | [ "transparent"; name ], None -> add_transparency c { name; modes = None } xs
              | [ "transparent" ], Some m -> add_transparency c m xs
              | words, qualified ->
                  let qualified =
                    Option.to_list (Option.map Options.Modality.string_of_gen_name qualified) in
                  invalid c.loc
                    (Printf.sprintf "unknown clause '%s'" (String.concat " " (words @ qualified)))))
        (match fields with
        | Some f -> f.clauses
        | None -> []);
      let name = List.map fst theory.value in
      let base =
        match Options.Theories.find name with
        | Some e ->
            if Options.Theories.is_discrete e then
              invalid theory.loc
                (Printf.sprintf
                   "select modal discreteness by a 'discrete' clause, as in '%s (discrete ≔ p)'"
                   (Options.Theories.to_string (Option.get e.discrete_of)))
            else e
        | None ->
            invalid theory.loc
              (Printf.sprintf "unknown mode theory '%s'" (Options.Theories.to_string name)) in
      (* Being discrete is a property a mode theory has *relative to directions of parametricity*, so a "discrete" clause names the directions, as in "tconn (discrete ≔ p)", which must have been declared by "parametric" settings.  The direction of higher observational type theory can't be discrete. *)
      let theory, discrete =
        match !discrete with
        | None -> (base.name, [])
        | Some (loc, letters) -> (
            match Options.Theories.find_discrete base with
            | None ->
                invalid loc
                  (Printf.sprintf "the %s mode theory has no discrete variant"
                     (Options.Theories.to_string base.name))
            | Some e ->
                if letters = [] then
                  invalid loc
                    "a 'discrete' clause must name at least one direction of parametricity";
                let letters =
                  List.map
                    (fun (letter : _ located) ->
                      if
                        String.length letter.value <> 1
                        || letter.value.[0] < 'a'
                        || letter.value.[0] > 'z'
                      then
                        invalid letter.loc
                          "the letter of a direction must be a single lowercase letter";
                      let c = letter.value.[0] in
                      if c = Options.hott_letter then
                        fatal ?loc:letter.loc (Discrete_direction (c, `Hott))
                      else if
                        not (List.exists (fun (d : Options.direction) -> d.letter = c) o.directions)
                      then fatal ?loc:letter.loc (Discrete_direction (c, `Undeclared));
                      c)
                    letters in
                (e.name, List.sort_uniq compare letters)) in
      Options.complete
        {
          o with
          theory;
          discrete;
          modes = List.map (fun (x : _ located) -> x.value) !modes;
          modalities = List.map (fun (x : _ located) -> x.value) !modalities;
          modalcells = List.map (fun (x : _ located) -> x.value) !modalcells;
          (* The overrides are sorted by modality name, so that the same set of them compares equal however it was written. *)
          transparencies = List.sort compare !transparencies;
        }
  (* Abbreviations, which expand to a combination of the above. *)
  | Dtt _ ->
      let o = Options.add_direction o { letter = 'd'; names = []; arity = 1; internal = false } in
      { o with theory = [ "discrete"; "tconn" ]; discrete = [ 'd' ] }
  | Guarded _ -> { o with theory = [ "strongly"; "guarded" ] }

module Parse = struct
  open Parse

  (* The final result of parsing a command is the command together with its range: from the start of its first token to the end of its last one.  Since the whitespace and comments following a token are not part of its range, the range of a command doesn't include any comments after it, nor the token following it that the parser had to look at to know that the command was over.  Eof consumes no tokens, so it has no range. *)
  module C = Combinators (struct
    (* The command is None only in the results of the parsers that look ahead without parsing the next command: past the option block of a source, when that command depends on the type theory (see [pretheory_command] below), and after a single interactive command (see [peek_eof] below). *)
    type t = Asai.Range.t option * Command.t option
  end)

  open C.Basic

  let token x = step "" (fun state _ (tok, w) -> if tok = x then Some (w, state) else None)

  let ident =
    step "" (fun state _ (tok, w) ->
        match tok with
        | Ident name -> Some ((name, w), state)
        | _ -> None)

  let variable =
    let* loc, (xs, w) =
      located
        (step "" (fun state _ (tok, w) ->
             match tok with
             | Ident xs -> Some ((Some xs, w), state)
             | Underscore -> Some ((None, w), state)
             | _ -> None)) in
    match xs with
    | Some [ x ] when Lexer.valid_var x -> return (Some x, w)
    | None -> return (None, w)
    | Some xs -> fatal ~loc:(Range.convert loc) (Invalid_variable xs)

  let parameter : type p. (unit, string, p) Perhaps.or_else -> p Parameter.t C.Basic.t =
   fun multiple ->
    let* wslparen = token LParen in
    let* varsloc, (name, names) = located (one_or_more variable) in
    let names :
        ((string option * Whitespace.t list) list, string * Whitespace.t list, p) Perhaps.or_else =
      match multiple with
      | Some () -> Some (name :: names)
      | Else str -> (
          match (name, names) with
          | _, _ :: _ ->
              fatal ~loc:(Range.convert varsloc)
                (Parse_error ("multiple variables not allowed in " ^ str))
          | (None, _), [] ->
              fatal ~loc:(Range.convert varsloc) (Parse_error ("placeholder not allowed in " ^ str))
          | (Some x, ws), [] -> Else (x, ws)) in
    let* wscolon = token Colon in
    let* modality_or_ty = C.term [ RParen; Op "|" ] in
    let* modality, wsbar, ty, wsrparen =
      (let* wsrparen = token RParen in
       return ([], [], modality_or_ty, wsrparen))
      </> let* wsbar = token (Op "|") in
          let* ty = C.term [ RParen ] in
          let* wsrparen = token RParen in
          let (Wrap modality) = modality_or_ty in
          let modality =
            match (multiple, modality) with
            (* A typed binder in a notation can have a placeholder for its modality. *)
            | Else _, { value = Placeholder ws; loc } -> [ locate_opt loc (any_modality, ws) ]
            | _ -> (get_modality Fun.id modality).value in
          return (modality, wsbar, ty, wsrparen) in
    let ty : (wrapped_parse, string * Whitespace.t list, p) Perhaps.or_else =
      match multiple with
      | Some () -> Some ty
      | Else str -> (
          match ty with
          | Wrap { value = Ident ([ name ], ws); _ } -> Else (name, ws)
          | Wrap { loc; _ } -> fatal ?loc (Parse_error ("type in " ^ str ^ " must be a variable")))
    in
    let modality = locate_modality modality in
    return ({ wslparen; names; wscolon; modality; wsbar; ty; wsrparen } : p Parameter.t)

  let axiom =
    let* wsaxiom = token Axiom in
    let* nameloc, (name, wsname) = located ident in
    let loc = Some (Range.convert nameloc) in
    if not (Lexer.valid_ident name) then fatal ?loc (Invalid_constant_name (name, None));
    let* parameters = zero_or_more (parameter (Some ())) in
    let* wscolon = token Colon in
    (* Axioms live at a mode and are always available.  MODALTODO: "Postulates" live under a modality, like variables at the beginning of the context.  *)
    let* ty = C.term [] in
    return (Command.Axiom { wsaxiom; name; loc; wsname; parameters; wscolon; ty })

  let def tok =
    let* wsdef = token tok in
    let* nameloc, (name, wsname) = located ident in
    let loc = Some (Range.convert nameloc) in
    if not (Lexer.valid_ident name) then fatal ?loc (Invalid_constant_name (name, None));
    let* parameters = zero_or_more (parameter (Some ())) in
    let* ty, wscoloneq, tm =
      (let* wscolon = token Colon in
       (* Definitions can't currently be under a modality (though their parameters can).  MODALTODO: Could they? *)
       let* ty = C.term [ Coloneq ] in
       let* wscoloneq = token Coloneq in
       let* tm = C.term [] in
       return (Some (wscolon, ty), wscoloneq, tm))
      </>
      let* wscoloneq = token Coloneq in
      let* tm = C.term [] in
      return (None, wscoloneq, tm) in
    return ({ wsdef; name; loc; wsname; parameters; ty; wscoloneq; tm } : def)

  let def_and =
    let* first = def Def in
    let* rest = zero_or_more (def And) in
    return (Command.Def (first :: rest))

  (* Even if a term solving a hole parses in the hole's position, if that position is in an application spine, we parenthesize it for readability when its edge facing a juxtaposition is word-like, as the unparser does (see Unparse.word_like_notation).  A hole that is an application argument has left tightness interval (+ω,+ω], and one that is a head or an argument followed by another argument (or a field projection) has right tightness interval [+ω,+ω]; no other positions have these intervals. *)
  let juxtaposition_parens (li : No.interval) (ri : No.interval) tm =
    let left_juxt =
      match li with
      | No.Interval { strictness = Strict; endpoint } -> No.equalb endpoint No.plus_omega
      | _ -> false in
    let right_juxt =
      match ri with
      | No.Interval { strictness = Nonstrict; endpoint } -> No.equalb endpoint No.plus_omega
      | _ -> false in
    (left_juxt && word_like_notation `Left tm) || (right_juxt && word_like_notation `Right tm)

  let integer =
    step "" (fun state _ (tok, ws) ->
        match tok with
        | Ident [ num ] -> Option.map (fun n -> ((n, ws), state)) (int_of_string_opt num)
        | _ -> None)

  (* Go back in time for parsing only, to use the notations in scope at a given instant.  The usual origin algebraic effect doesn't mesh well with the continuation-based parser monad, so we have to use the built-in parser state. *)
  let set_instant ?severity past =
    match Origin.current () with
    | Instant now when Instant.(past <= now) -> set (Instant past)
    | _ -> fatal ?severity (Invalid_instant (Origin.to_string (Instant past)))

  (* Look up a hole while parsing a command that refers to it.  Such commands are only allowed in interactive mode, and we have to check that here, since this happens before the check in "execute": outside interactive mode a hole may exist, but it has no instant to go back to. *)
  let find_hole (cmd : string) (number : int) : Global.find_hole =
    match Origin.current () with
    | Instant _ -> Global.find_hole number
    | Top | File _ -> fatal (Forbidden_interactive_command cmd)

  let echo =
    let* wsecho, mode =
      (let* wsecho = token Echo in
       return (wsecho, `Echo))
      </> (let* wsecho = token Synth in
           return (wsecho, `Synth))
      </> let* wsecho = token About in
          return (wsecho, `About) in
    let* number, wsin, wsnumber, tm =
      (let* wsin = token In in
       let* number, wsnumber = integer in
       let cmd =
         match mode with
         | `Echo -> "echo in"
         | `Synth -> "synth in"
         | `About -> "about in" in
       let (Found_hole { instant; _ }) = find_hole cmd number in
       let* () = set_instant instant in
       let* tm = C.term [] in
       return (Some number, wsin, wsnumber, tm))
      </> let* tm = C.term [] in
          return (None, [], [], tm) in
    return (Command.Echo { wsecho; number; wsin; wsnumber; tm; mode })

  let tightness : (Whitespace.t list * No.wrapped option * Whitespace.t list * Whitespace.t list) t
      =
    (let* wslparen = token LParen in
     let* sign =
       (let* minusloc, wsminus = located (token (Op "-")) in
        if not (List.is_empty wsminus) then
          fatal ~loc:(Range.convert minusloc) (Parse_error "invalid sign");
        return Q.neg)
       </> return (fun x -> x) in
     let* tloc, (tight, wstight) = located ident in
     let* wsrparen = token RParen in
     let tight = String.concat "." tight in
     match No.of_rat (sign (Q.of_string tight)) with
     | Some tight -> return (wslparen, Some tight, wstight, wsrparen)
     | None | (exception Invalid_argument _) ->
         fatal ~loc:(Range.convert tloc) (Invalid_tightness tight))
    </> return ([], None, [], [])

  let is_pattern_token : Token.t -> bool = function
    | LBracket
    | RBracket
    | LBrace
    | RBrace
    | Arrow
    | Mapsto
    | DblMapsto
    | Colon
    | Coloneq
    | DblColoneq
    | Pluseq
    | Dot
    | Ellipsis -> true
    | _ -> false

  let pattern_token =
    step "" (fun state _ (tok, ws) ->
        match tok with
        | String str -> (
            match Lexer.single str with
            (* Currently we hard code a `Nobreak space after each *symbol* in a notation.  Only certain kinds of token are allowed. *)
            | Some (Op _ as tok) | Some (Ident [ _ ] as tok) -> Some (`Op (tok, `Nobreak, ws), state)
            | Some tok when is_pattern_token tok -> Some (`Op (tok, `Nobreak, ws), state)
            | _ -> fatal (Invalid_notation_symbol str))
        | _ -> None)

  let pattern_var =
    let* loc, (x, ws) = located ident in
    match x with
    (* Currently we hard code a `Break space after each *variable* in a notation. *)
    | [ x ] when Lexer.valid_var x -> return (`Var (User.Pattern.Plain (x, ws), `Break))
    | _ -> fatal ~loc:(Range.convert loc) (Invalid_variable x)

  (* A typed binder "(x : A)" or "(x :μ| A)" in a pattern. *)
  let pattern_typed =
    let* b = parameter (Else "typed binder") in
    (* As for an ordinary variable, we hard code a `Break space after a typed binder. *)
    return (`Var (User.Pattern.Typed b, `Break))

  let pattern_ellipsis =
    let* ws = token Ellipsis in
    return (`Ellipsis ws)

  (* The function fixity_of_pattern "typechecks" a user notation pattern, verifying all the invariants and producing an element of User.Pattern.t in which those invariants are statically guaranteed.  It also interprets ellipses to produce a fixity: a starting ellipse before a variable means left-associative, an ending ellipse after a variable means right-associative, and any other use of ellipses is an error. *)

  type fixity_and_pattern =
    | Fix_pat :
        ('left, 'tight, 'right) fixity * ('left, 'right) User.Pattern.t
        -> fixity_and_pattern

  let fixity_of_pattern pat tight =
    let rec go : type left right.
        [ `Var of User.Pattern.slot * space
        | `Op of Token.t * space * Whitespace.t list
        | `Ellipsis of Whitespace.t list ]
        Bwd.t ->
        (left, right) User.Pattern.t ->
        right User.Pattern.right_t =
     fun bwd_pat new_pat ->
      match bwd_pat with
      | Emp -> Right new_pat
      | Snoc (bwd_pat, `Var v) -> go bwd_pat (User.Pattern.var v new_pat)
      | Snoc (bwd_pat, `Op v) -> go bwd_pat (Op (v, new_pat))
      | Snoc (_, `Ellipsis _) -> fatal (Unimplemented "internal ellipses in notation") in
    let opnil (a, _, c) = User.Pattern.Op_nil (a, c) in
    let varnil v (a, _) = User.Pattern.Var_nil (v, a) in
    match pat with
    | [] -> fatal (Invalid_notation_pattern "empty")
    | [ `Ellipsis _ ] -> fatal (Invalid_notation_pattern "has no symbols")
    | `Ellipsis _ :: `Op _ :: _ ->
        fatal (Invalid_notation_pattern "prefix/outfix notation can't be left-associative")
    | `Ellipsis _ :: `Ellipsis _ :: _ -> fatal (Invalid_notation_pattern "too many ellipses")
    | `Op v :: pat -> (
        match Bwd.of_list pat with
        | Emp ->
            if Option.is_some tight then fatal Fixity_mismatch;
            (Fix_pat (Outfix, opnil v), [])
        | Snoc (bwd_pat, `Op w) ->
            if Option.is_some tight then fatal Fixity_mismatch;
            let (Right new_pat) = go bwd_pat (opnil w) in
            (Fix_pat (Outfix, Op (v, new_pat)), [])
        | Snoc (Snoc (bwd_pat, `Op o), `Var w) ->
            let (No.Wrap tight) = tight <|> Fixity_mismatch in
            let (Right new_pat) = go bwd_pat (varnil o w) in
            (Fix_pat (Prefix tight, Op (v, new_pat)), [])
        | Snoc (Emp, `Var w) ->
            let (No.Wrap tight) = tight <|> Fixity_mismatch in
            (Fix_pat (Prefix tight, varnil v w), [])
        | Snoc (Snoc (_, `Var _), `Var _) ->
            fatal (Invalid_notation_pattern "missing symbol between variables")
        | Snoc (Snoc (_, `Ellipsis _), `Var _) ->
            fatal (Unimplemented "internal ellipses in notation")
        | Snoc (Snoc (Snoc (bwd_pat, `Op o), `Var w), `Ellipsis ws) ->
            let (No.Wrap tight) = tight <|> Fixity_mismatch in
            let (Right new_pat) = go bwd_pat (varnil o w) in
            (Fix_pat (Prefixr tight, Op (v, new_pat)), ws)
        | Snoc (Snoc (_, `Op _), `Ellipsis _) | Snoc (_, `Ellipsis _) ->
            fatal (Invalid_notation_pattern "postfix/outfix notation can't be right-associative"))
    | `Var v :: pat -> (
        match Bwd.of_list pat with
        | Emp | Snoc (Emp, `Ellipsis _) -> fatal (Invalid_notation_pattern "has no symbols")
        | Snoc (bwd_pat, `Op w) ->
            let (No.Wrap tight) = tight <|> Fixity_mismatch in
            let (Right new_pat) = go bwd_pat (opnil w) in
            (Fix_pat (Postfix tight, User.Pattern.var v new_pat), [])
        | Snoc (Snoc (bwd_pat, `Op o), `Var w) ->
            let (No.Wrap tight) = tight <|> Fixity_mismatch in
            let (Right new_pat) = go bwd_pat (varnil o w) in
            (Fix_pat (Infix tight, User.Pattern.var v new_pat), [])
        | Snoc (Snoc (Snoc (bwd_pat, `Op o), `Var w), `Ellipsis ws) ->
            let (No.Wrap tight) = tight <|> Fixity_mismatch in
            let (Right new_pat) = go bwd_pat (varnil o w) in
            (Fix_pat (Infixr tight, User.Pattern.var v new_pat), ws)
        | Snoc (Snoc (_, `Var _), `Var _)
        | Snoc (Emp, `Var _)
        | Snoc (Snoc (Snoc (_, `Var _), `Var _), `Ellipsis _)
        | Snoc (Snoc (Emp, `Var _), `Ellipsis _) ->
            fatal (Invalid_notation_pattern "missing symbol between variables")
        | Snoc (Snoc (_, `Ellipsis _), `Var _)
        | Snoc (Snoc (Snoc (_, `Ellipsis _), `Var _), `Ellipsis _) ->
            fatal (Unimplemented "internal ellipses in notation")
        | Snoc (Snoc (_, `Op _), `Ellipsis _) ->
            fatal (Invalid_notation_pattern "postfix/outfix notation can't be right-associative")
        | Snoc (Snoc (_, `Ellipsis _), `Ellipsis _) ->
            fatal (Invalid_notation_pattern "too many ellipses"))
    | `Ellipsis ws :: `Var v :: pat -> (
        match Bwd.of_list pat with
        | Emp -> fatal (Invalid_notation_pattern "has no symbols")
        | Snoc (bwd_pat, `Op w) ->
            let (No.Wrap tight) = tight <|> Fixity_mismatch in
            let (Right new_pat) = go bwd_pat (opnil w) in
            (Fix_pat (Postfixl tight, User.Pattern.var v new_pat), ws)
        | Snoc (Snoc (bwd_pat, `Op o), `Var w) ->
            let (No.Wrap tight) = tight <|> Fixity_mismatch in
            let (Right new_pat) = go bwd_pat (varnil o w) in
            (Fix_pat (Infixl tight, User.Pattern.var v new_pat), ws)
        | Snoc (Snoc (_, `Var _), `Var _) | Snoc (Emp, `Var _) ->
            fatal (Invalid_notation_pattern "missing symbol between variables")
        | Snoc (Snoc (_, `Ellipsis _), `Var _) ->
            fatal (Unimplemented "internal ellipses in notation")
        | Snoc (_, `Ellipsis _) ->
            fatal (Invalid_notation_pattern "can't be both right and left associative"))

  let notation_head =
    step "" (fun state _ (tok, ws) ->
        match tok with
        | Ident name -> Some ((`Constant name, ws), state)
        | Constr (c, []) -> Some ((`Constr c, ws), state)
        | _ -> None)

  let notation_var =
    let* loc, (x, ws) = located ident in
    match x with
    | [ x ] when Lexer.valid_var x -> return (x, ws)
    | _ -> fatal ~loc:(Range.convert loc) (Invalid_variable x)

  (* An argument of the head of a notation: a variable, or an abstraction "(x y ↦ b)" of a variable over others. *)
  let notation_arg =
    (let* x, ws = notation_var in
     return (Notn_arg (x, ws)))
    </> let* wslparen = token LParen in
        let* b, bs = one_or_more notation_var in
        let* wsmapsto = token Mapsto in
        let* body = notation_var in
        let* wsrparen = token RParen in
        return (Notn_abs { wslparen; binders = b :: bs; wsmapsto; body; wsrparen })

  let notation =
    let* wsnotation = token Notation in
    let* wslparen, tight, wstight, wsrparen = tightness in
    let* loc, (pat, pattern) =
      located (one_or_more (pattern_token </> pattern_var </> pattern_typed </> pattern_ellipsis))
    in
    let loc = Some (Range.convert loc) in
    let pattern = pat :: pattern in
    let Fix_pat (fixity, pattern), wsellipsis = fixity_of_pattern pattern tight in
    let* wscoloneq = token Coloneq in
    let* head, wshead = notation_head in
    let* args = zero_or_more notation_arg in
    return
      (Command.Notation
         {
           fixity;
           wsnotation;
           wstight;
           wslparen;
           wsellipsis;
           loc;
           wsrparen;
           pattern;
           wscoloneq;
           head;
           wshead;
           args;
         })

  let path =
    ident
    </> let* wsdot = token Dot in
        return ([], wsdot)

  let rec modifier () =
    let* m =
      step "" (fun state _ (tok, ws) ->
          match tok with
          | Ident [ "all" ] -> Some (`All ws, state)
          | Ident [ "id" ] -> Some (`Id ws, state)
          | Only -> Some (`Only ws, state)
          | In -> Some (`In ws, state)
          | Ident [ "none" ] -> Some (`None ws, state)
          | Ident [ "except" ] -> Some (`Except ws, state)
          | Ident [ "renaming" ] -> Some (`Renaming ws, state)
          | Ident [ "seq" ] -> Some (`Seq ws, state)
          | Ident [ "union" ] -> Some (`Union ws, state)
          | _ -> None) in
    match m with
    | `All wsall -> return (All { wsall })
    | `Id wsid -> return (Id { wsid })
    | `Only wsonly ->
        let* path, wspath = path in
        return (Only { wsonly; path; wspath })
    | `In wsin ->
        let* path, wspath = path in
        let* op = modifier () in
        return (In { wsin; path; wspath; op })
    | `None wsnone -> return (MNone { wsnone })
    | `Except wsexcept ->
        let* path, wspath = path in
        return (Except { wsexcept; path; wspath })
    | `Renaming wsrenaming ->
        let* source, wssource = path in
        let* target, wstarget = path in
        return (Renaming { wsrenaming; source; wssource; target; wstarget })
    | `Seq wsseq ->
        let* wslparen = token LParen in
        let* ops =
          zero_or_more_fold_left Bwd.Emp
            (fun x y -> return (Snoc (x, y)))
            (backtrack
               (let* op = modifier () in
                let* wssemi = token (Op ",") in
                return (op, wssemi))
               "") in
        let* lastop = optional (modifier ()) in
        let ops =
          Bwd.fold_right
            (fun x y -> x :: y)
            ops
            (Option.fold ~none:[] ~some:(fun x -> [ (x, []) ]) lastop) in
        let* wsrparen = token RParen in
        return (Seq { wsseq; wslparen; ops; wsrparen })
    | `Union wsunion ->
        let* wslparen = token LParen in
        let* ops =
          zero_or_more_fold_left Bwd.Emp
            (fun x y -> return (Snoc (x, y)))
            (backtrack
               (let* op = modifier () in
                let* wssemi = token (Op ",") in
                return (op, wssemi))
               "") in
        let* lastop = optional (modifier ()) in
        let ops =
          Bwd.fold_right
            (fun x y -> x :: y)
            ops
            (Option.fold ~none:[] ~some:(fun x -> [ (x, []) ]) lastop) in
        let* wsrparen = token RParen in
        return (Union { wsunion; wslparen; ops; wsrparen })

  let import =
    let* wsimport, export =
      (let* wsimport = token Import in
       return (wsimport, false))
      </> let* wsimport = token Export in
          return (wsimport, true) in
    let* origin, wsorigin =
      step "" (fun state _ (tok, ws) ->
          match tok with
          | String file -> Some ((`File file, ws), state)
          | Ident x -> Some ((`Path x, ws), state)
          | Dot -> Some ((`Path [], ws), state)
          | _ -> None) in
    let* op =
      optional
        (backtrack
           (let* wsbar = token (Op "|") in
            let* m = modifier () in
            return (wsbar, m))
           "") in
    return (Import { wsimport; export; origin; wsorigin; op })

  let chdir =
    let* wschdir = token Chdir in
    let* dir, wsdir =
      step "" (fun state _ (tok, ws) ->
          match tok with
          | String dir -> Some ((dir, ws), state)
          | _ -> None) in
    return (Chdir { wschdir; dir; wsdir })

  let solve =
    let* wssolve = token Solve in
    let* number, wsnumber = integer in
    let* column, wscolumn = integer </> return (0, []) in
    let* coloneqloc, wscoloneq = located (token Coloneq) in
    let coloneqloc = Range.convert coloneqloc in
    let (Found_hole { instant; li; ri; stops; _ }) = find_hole "solve" number in
    let stops =
      match stops with
      | Token.Stops stops -> stops
      | _ -> fatal (Anomaly "hole has ending tokens of unknown kind") in
    let* () = set_instant instant in
    (* We parse the term in the position of the hole, with its tightness intervals and the tokens that would end a term there (such as the next token of an enclosing notation, which the term might otherwise contain at top level).  This way any holes in the term remember the situation they will actually be in when it is inserted in place of the hole.  To tell whether it parses there, we compare with where it would end when parsed at top level.  If it doesn't parse there, or if it should be parenthesized anyway for readability (see below), we instead parse it at top level and mark it to be parenthesized; then its holes are in the situation of the interior of parentheses, which is the same as top level except for the closing parenthesis. *)
    let* tm, parenthesized =
      backtrack
        (let* toprng, _ = followed_by (located (C.term [])) "" in
         let* rng, (Wrap tm as wtm) = located (C.term ~li ~ri stops) in
         if
           Fmlib_parse.Position.byte_offset (snd rng)
           = Fmlib_parse.Position.byte_offset (snd toprng)
           && not (juxtaposition_parens li ri tm)
         then return (wtm, false)
         else unexpected "")
        ""
      </> let* tm = C.term [] in
          return (tm, true) in
    return
      (Solve
         { wssolve; number; wsnumber; column; wscolumn; coloneqloc; wscoloneq; tm; parenthesized })

  let split =
    let* wssplit = token Split in
    let* number, wsnumber = integer in
    let* wscoloneq = token Coloneq in
    let (Found_hole { instant; _ }) = find_hole "split" number in
    let* () = set_instant instant in
    let* tm = C.term [] in
    let* tms =
      zero_or_more
        (let* wscomma = token (Op ",") in
         let* tm = C.term [] in
         return (wscomma, tm)) in
    let tms = ([], tm) :: tms in
    return (Split { wssplit; number; wsnumber; wscoloneq; tms; printed_term = PPrint.empty })

  let show =
    let* wsshow = token Show in
    let* what =
      step "" (fun state _ (tok, ws) ->
          match tok with
          | Ident [ "hole" ] -> Some (`Hole ws, state)
          | Ident [ "holes" ] -> Some (`Holes ws, state)
          | _ -> None) in
    let* what, wswhat =
      match what with
      | `Hole ws ->
          let* number, wsnumber = integer in
          return (`Hole (ws, number), wsnumber)
      | `Holes ws -> return (`Holes, ws) in
    return (Show { wsshow; what; wswhat })

  let chars_of_token : Token.t -> Display.chars Display.toggle option = function
    | Ident [ "unicode" ] -> Some (`Set `Unicode)
    | Ident [ "ascii" ] -> Some (`Set `ASCII)
    | Ident [ "toggle" ] -> Some `Toggle
    | _ -> None

  let show_of_token : Token.t -> Display.show Display.toggle option = function
    | Ident [ "on" ] -> Some (`Set `Show)
    | Ident [ "off" ] -> Some (`Set `Hide)
    | Ident [ "toggle" ] -> Some `Toggle
    | _ -> None

  (* A variable name in "display variables" is like "variable" above, except that underscores are not allowed. *)
  let display_variable =
    let* loc, (xs, w) =
      located
        (step "" (fun state _ (tok, w) ->
             match tok with
             | Ident xs -> Some ((Some xs, w), state)
             | Underscore -> Some ((None, w), state)
             | _ -> None)) in
    match xs with
    | Some [ x ] when Lexer.valid_var x -> return (x, w)
    | Some xs -> fatal ~loc:(Range.convert loc) (Invalid_variable xs)
    | None -> fatal ~loc:(Range.convert loc) (Invalid_variable [ "_" ])

  let display =
    let* wsdisplay = token Display in
    let* what, wswhat =
      step "" (fun state _ (tok, ws) ->
          match tok with
          | Ident [ "chars" ] -> Some ((`Chars, ws), state)
          | Ident [ "implicits" ] -> Some ((`Implicits, ws), state)
          | Ident [ "notations" ] -> Some ((`Notations, ws), state)
          | Ident [ "modes" ] -> Some ((`Modes, ws), state)
          | Let -> Some ((`Lets, ws), state)
          | Ident [ "degeneracy" ] -> Some ((`Degeneracy, ws), state)
          | Ident [ "size" ] -> Some ((`Size, ws), state)
          | Ident [ "unique" ] -> Some ((`Unique, ws), state)
          | Ident [ "variables" ] -> Some ((`Variables, ws), state)
          | _ -> None) in
    match what with
    | `Chars ->
        let* wscoloneq = token Coloneq in
        step "" (fun state _ (tok, ws) ->
            let open Monad.Ops (Monad.Maybe) in
            let* chars = chars_of_token tok in
            return (Display { wsdisplay; wscoloneq; what = `Chars (wswhat, chars, ws) }, state))
    | `Implicits ->
        let* wscoloneq = token Coloneq in
        step "" (fun state _ (tok, ws) ->
            let open Monad.Ops (Monad.Maybe) in
            let* show = show_of_token tok in
            return (Display { wsdisplay; wscoloneq; what = `Implicits (wswhat, show, ws) }, state))
    | `Notations ->
        let* wscoloneq = token Coloneq in
        step "" (fun state _ (tok, ws) ->
            let open Monad.Ops (Monad.Maybe) in
            let* show = show_of_token tok in
            return (Display { wsdisplay; wscoloneq; what = `Notations (wswhat, show, ws) }, state))
    | `Modes ->
        let* wscoloneq = token Coloneq in
        step "" (fun state _ (tok, ws) ->
            let open Monad.Ops (Monad.Maybe) in
            let* show = show_of_token tok in
            return (Display { wsdisplay; wscoloneq; what = `Modes (wswhat, show, ws) }, state))
    | `Lets ->
        let* wscoloneq = token Coloneq in
        step "" (fun state _ (tok, ws) ->
            let open Monad.Ops (Monad.Maybe) in
            let* lets =
              match tok with
              | Ident [ "names" ] -> Some (`Set `Names)
              | Ident [ "environments" ] -> Some (`Set `Environments)
              | Ident [ "definitions" ] -> Some (`Set `Definitions)
              | Ident [ "cycle" ] -> Some `Cycle
              | _ -> None in
            return (Display { wsdisplay; wscoloneq; what = `Lets (wswhat, lets, ws) }, state))
    | `Degeneracy ->
        let* wsnames = token (Ident [ "names" ]) in
        let* wscoloneq = token Coloneq in
        let* number, wsnumber = integer in
        return
          (Display
             { wsdisplay; wscoloneq; what = `Degeneracy_names (wswhat, wsnames, number, wsnumber) })
    | `Size ->
        let* wscoloneq = token Coloneq in
        step "" (fun state _ (tok, ws) ->
            let size =
              match tok with
              | Ident [ ("∞" | "infinity") ] -> Some None
              | Ident [ num ] -> (
                  match int_of_string_opt num with
                  | Some n when n > 0 -> Some (Some n)
                  | _ -> None)
              | _ -> None in
            Option.map
              (fun size ->
                (Display { wsdisplay; wscoloneq; what = `Size (wswhat, size, ws) }, state))
              size)
    | `Unique ->
        let* wsb = token (Ident [ "keys" ]) in
        let* wscoloneq = token Coloneq in
        step "" (fun state _ (tok, ws) ->
            let open Monad.Ops (Monad.Maybe) in
            let* show = show_of_token tok in
            return
              (Display { wsdisplay; wscoloneq; what = `Unique_keys (wswhat, wsb, show, ws) }, state))
    | `Variables ->
        let* wscoloneq = token Coloneq in
        let* x, wsx = display_variable in
        let* xs =
          zero_or_more
            (let* wscomma = token (Op ",") in
             let* x, wsx = display_variable in
             return (wscomma, x, wsx)) in
        return (Display { wsdisplay; wscoloneq; what = `Variables (wswhat, ([], x, wsx) :: xs) })

  let implicit_of_token : Token.t -> [ `Implicit | `Explicit ] option = function
    | Ident [ "implicit" ] -> Some `Implicit
    | Ident [ "explicit" ] -> Some `Explicit
    | _ -> None

  (* A single word in an "option" command.  Anything that lexes as an atomic identifier is allowed, including numerals (for "arity") and the unicode names of modes and modalities. *)
  let option_word =
    let* wloc, (w, ws) =
      located
        (step "" (fun state _ (tok, ws) ->
             match tok with
             | Ident [ x ] -> Some ((x, ws), state)
             | _ -> None)) in
    return (locate (Range.convert wloc) w, ws)

  let option_words =
    let* w = option_word in
    let* ws = zero_or_more option_word in
    return (w :: ws)

  (* One clause of a parenthesized list: either a bare list of words, as in "(rel, Br)", or a label and a ≔ followed by words, as in "(modes ≔ Type Disc)".  We parse the words first and only then look for a ≔, so that the two cases don't have to be told apart in advance.  The words of a label can be followed by a qualified modality, as in "(transparent (♭ : Type → Type) ≔ any)". *)
  let option_qualified =
    let* wslparenq = token LParen in
    let* modality = option_word in
    let* wscolon = token Colon in
    let* src = option_word in
    let* wsarrow = token Arrow in
    let* tgt = option_word in
    let* wsrparenq = token RParen in
    return { Command.wslparenq; modality; wscolon; src; wsarrow; tgt; wsrparenq }

  let option_clause wscomma =
    let* label_words = option_words in
    let labeled qualified =
      let* wscoloneq = token Coloneq in
      let* words = option_words in
      return { Command.wscomma; label = Some { label_words; qualified; wscoloneq }; words } in
    (let* qualified = option_qualified in
     labeled (Some qualified))
    </> labeled None
    </> return { Command.wscomma; label = None; words = label_words }

  (* A parenthesized comma-separated list of clauses, such as "(rel, Br)" or "(modes ≔ Type Disc, modalities ≔ tri box)". *)
  let option_parens =
    let* wslparen = token LParen in
    let* floc, first = located (option_clause []) in
    let first = locate (Range.convert floc) first in
    let* rest =
      zero_or_more
        (let* wscomma = token (Op ",") in
         let* rloc, rest = located (option_clause wscomma) in
         return (locate (Range.convert rloc) rest)) in
    let* wsrparen = token RParen in
    return { Command.wslparen; clauses = first :: rest; wsrparen }

  (* "option parametric" declares a direction of parametricity, so it has its own syntax naming that direction rather than a list of clauses. *)
  let option_parametric wsparametric =
    let* letter, wsletter = option_word in
    let* names = optional option_parens in
    let* wscoloneq = token Coloneq in
    let* arity, wsarity = option_word in
    let* flags = optional option_parens in
    return
      (Command.Parametric
         { wsparametric; letter; wsletter; names; wscoloneq; arity; wsarity; flags })

  (* "option modal" names a mode theory, which can be several words, and may then rename its modes, modalities, and cells. *)
  let option_modal wsmodal =
    let* wscoloneq = token Coloneq in
    let* tloc, theory = located option_words in
    let theory = locate (Range.convert tloc) (List.map (fun (x, w) -> (x.value, w)) theory) in
    let* fields = optional option_parens in
    return (Command.Modal { wsmodal; wscoloneq; theory; fields })

  let option_setting =
    let* what, wswhat = option_word in
    match what.value with
    | "parametric" -> option_parametric wswhat
    | "modal" -> option_modal wswhat
    | "dtt" -> return (Command.Dtt { wsdtt = wswhat })
    | "guarded" -> return (Command.Guarded { wsguarded = wswhat })
    | _ -> fatal ?loc:what.loc (Invalid_option (what.value, "unknown option"))

  let option =
    let* optloc, wsoption = located (token Option) in
    let* firstloc, first = located option_setting in
    let* rest =
      zero_or_more
        (let* wsand = token And in
         let* sloc, setting = located option_setting in
         let setting = locate (Range.convert sloc) setting in
         return (wsand, setting)) in
    let first = locate (Range.convert firstloc) first in
    return (Command.Option { loc = Range.convert optloc; wsoption; first; rest })

  let undo =
    let* wsundo = token Undo in
    let* count, wscount = integer in
    return (Command.Undo { wsundo; count; wscount })

  let section =
    let* wssection = token Section in
    let* prefixloc, (prefix, wsprefix) = located ident in
    if not (Lexer.valid_ident prefix) then
      fatal ~loc:(Range.convert prefixloc) (Invalid_section_name prefix);
    let* wscoloneq = token Coloneq in
    return (Command.Section { wssection; prefix; wsprefix; wscoloneq })

  let endcmd =
    let* wsend = token End in
    return (Command.End { wsend })

  let quit =
    let* wsquit = token Quit in
    return (Command.Quit wsquit)

  let bof =
    let* ws = C.bof in
    return (Command.Bof ws)

  let eof =
    let* () = expect_end () in
    return Command.Eof

  let rec fmt () =
    let* wsfmt = token Fmt in
    let* instant, wsinstant = integer in
    let instant = Instant.of_int instant in
    let* wscoloneq = token Coloneq in
    let* () = set_instant ~severity:Error instant in
    let* cmd = command () in
    return (Fmt { wsfmt; instant; wsinstant; wscoloneq; cmd })

  and command () =
    bof
    </> axiom
    </> def_and
    </> echo
    </> notation
    </> import
    </> chdir
    </> solve
    </> split
    </> show
    </> display
    </> option
    </> undo
    </> section
    </> fmt ()
    </> endcmd
    </> quit
    </> eof

  let command_or_echo () =
    command ()
    </> let* tm = C.term [] in
        return
          (Command.Echo { wsecho = []; number = None; wsin = []; wsnumber = []; tm; mode = `Echo })

  let located_command or_echo =
    let* rng, cmd = located (if or_echo then command_or_echo () else command ()) in
    match cmd with
    | Eof -> return (None, Some cmd)
    | _ -> return (Some (Range.convert_extent rng), Some cmd)

  (* The commands that don't depend on the type theory (see [precedes_theory] below), which can be parsed before it is fixed, along with the beginning and end of the source.  If the next command is anything else, we parse nothing and return None, leaving its first token in the lookahead so that a parser started afterwards with make_next sees it.  This works because every command begins with a keyword of its own (except an interactive echo without "echo", which depends on the type theory anyway), so its first token tells us whether it depends on the type theory, before we have to parse anything with notations that may not be installed yet, such as the universes, which are named after the modes of the mode theory. *)
  let pretheory_command =
    (let* rng, cmd = located (bof </> option </> chdir </> show </> display </> undo </> eof) in
     match cmd with
     | Eof -> return (None, Some cmd)
     | _ -> return (Some (Range.convert_extent rng), Some cmd))
    </> return (None, None)

  (* Succeeds with Eof at the end of the source, and otherwise with None, leaving the next token in the lookahead. *)
  let peek_eof =
    (let* cmd = eof in
     return (None, Some cmd))
    </> return (None, None)

  type open_source = Range.Data.t * [ `String of int * string | `File of In_channel.t ]

  (* Run a parser on an open source, from where the previous parser left off. *)
  let run_parser ((env, source) : open_source) (make : unit -> C.Lex_and_parse.t) :
      C.Lex_and_parse.t * open_source =
    Range.run ~env @@ fun () ->
    let out, p =
      match source with
      | `String (n, content) ->
          let n, p = C.Lex_and_parse.run_on_string_at n content (make ()) in
          (`String (n, content), p)
      | `File ic -> (`File ic, C.Lex_and_parse.run_on_channel ic (make ())) in
    (C.ensure_success p, (env, out))

  (* Start parsing a source.  The first command is always Bof. *)
  let start_parse ?(or_echo = false) source : C.Lex_and_parse.t * open_source =
    let src : open_source =
      match source with
      | `String src ->
          ( { source = `String src; length = Int64.of_int (String.length src.content) },
            `String (0, src.content) )
      | `File name -> (
          try
            let ic = In_channel.open_text name in
            ({ source = `File name; length = In_channel.length ic }, `File ic)
          with Sys_error _ -> fatal (No_such_file name)) in
    run_parser src @@ fun () ->
    C.Lex_and_parse.make Lexer.Parser.start
      (C.Basic.make_partial (Origin.current ()) (located_command or_echo))

  (* Parse the next command of a source.  If before_theory is supplied, the type theory may not have been fixed yet, so we first look ahead with [pretheory_command]; if the next command depends on the type theory, we call before_theory, which should fix it, and only then parse the command. *)
  let restart_parse ?(or_echo = false) ?before_theory (p : C.Lex_and_parse.t) (src : open_source) :
      C.Lex_and_parse.t * open_source =
    let next p parser () =
      C.Lex_and_parse.make_next p (C.Basic.make_partial (Origin.current ()) parser) in
    match before_theory with
    | None -> run_parser src (next p (located_command or_echo))
    | Some before_theory -> (
        let p, src = run_parser src (next p pretheory_command) in
        match C.Lex_and_parse.final p with
        | _, Some _ -> (p, src)
        | _, None ->
            before_theory ();
            run_parser src (next p (located_command or_echo)))

  (* Check that nothing follows a single interactive command.  If something does, it's either the beginning of another command or a parse error.  To tell which, we give the command parser only the next token, and see whether it accepts it.  We don't parse the rest of the other command, since it will never be executed, and parsing it can depend on the previous command having been executed: that command might be the one that fixes the type theory, or create the hole that a "solve" refers to. *)
  let ensure_end ?(or_echo = false) (p : C.Lex_and_parse.t) (src : open_source) : unit =
    let next p parser =
      C.Lex_and_parse.make_next p (C.Basic.make_partial (Origin.current ()) parser) in
    let p, (env, _) = run_parser src (fun () -> next p peek_eof) in
    match C.Lex_and_parse.final p with
    | _, Some _ -> ()
    | _, None ->
        Range.run ~env @@ fun () ->
        (* This only passes on the lookahead, without reading any more of the source. *)
        let p = next p (located_command or_echo) in
        if C.Lex_and_parse.(needs_more p || has_succeeded p) then fatal Too_many_commands
        else ignore (C.ensure_success p)

  (* The command that was parsed, and its range (see above).  The range of Bof is empty, and at the first token of the source. *)
  let final_located p =
    match C.Lex_and_parse.final p with
    | rng, Some cmd -> (rng, cmd)
    | _, None -> fatal (Anomaly "command not parsed after the option block")

  let final p = snd (final_located p)
  let has_consumed_end p = C.Lex_and_parse.has_consumed_end p
end

(* Parse a single command entered interactively, returning it with its range.  See Parse.restart_parse for before_theory. *)
let parse_single ?before_theory (content : string) :
    Whitespace.t list * Command.t Asai.Range.located option =
  let src : source = `String { content; title = None } in
  let p, src = Parse.start_parse ~or_echo:true src in
  match Parse.final p with
  | Bof ws ->
      let p, src = Parse.restart_parse ~or_echo:true ?before_theory p src in
      let loc, cmd = Parse.final_located p in
      if cmd <> Eof then (
        Parse.ensure_end ~or_echo:true p src;
        (ws, Some { value = cmd; loc }))
      else (ws, None)
  | _ -> Core.Reporter.fatal (Anomaly "interactive parse doesn't start with Bof")

(* Display a hole's context and type.  The printer for PHole re-evaluates them in the current global state, so that the user sees an up-to-date goal. *)
let show_hole = function
  | Global.Found_hole { instant; meta; termctx; ty; vars; _ } ->
      emit (Hole (Meta.name meta, PHole (Instant instant, vars, termctx, ty)))

let string_of_mode = function
  | `Echo -> "echo"
  | `Synth -> "synth"
  | `About -> "about"

let to_string : Command.t -> string = function
  | Axiom _ -> "axiom"
  | Def _ -> "def"
  | Echo { mode; _ } -> string_of_mode mode
  | Notation _ -> "notation"
  | Import _ -> "import"
  | Chdir _ -> "chdir"
  | Solve _ -> "solve"
  | Split _ -> "split"
  | Show _ -> "show"
  | Display _ -> "display"
  | Option _ -> "option"
  | Quit _ -> "quit"
  | Undo _ -> "undo"
  | Section _ -> "section"
  | Fmt _ -> "fmt"
  | End _ -> "end"
  | Bof _ -> "bof"
  | Eof -> "eof"

(* Whether a command requires an interactive mode (i.e. not interactive mode and not ProofGeneral interaction). *)
let needs_interactive : Command.t -> bool = function
  | Solve _ | Split _ | Show _ | Undo _ -> true
  | _ -> false

(* Whether a command doesn't depend on the type theory, so that it can be executed before the type theory is fixed, and doesn't end the option block at the beginning of a source, so it can precede the "option" command.  In particular, ProofGeneral sends a "chdir" before the first command in a buffer.  These must be the commands parsed by Parse.pretheory_command. *)
let precedes_theory : Command.t -> bool = function
  | Option _ | Chdir _ | Display _ | Show _ | Undo _ -> true
  | _ -> false

let is_option : Command.t -> bool = function
  | Option _ -> true
  | _ -> false

let is_import : Command.t -> bool = function
  | Import _ -> true
  | _ -> false

let condense : Command.t -> [ `Import | `Option | `None | `Bof ] = function
  | Import _ -> `Import
  | Option _ -> `Option
  | _ -> `None

let tok t : observation = Token (t, ([], None))

(* Subroutine for "split" that generates the cases in a multiple match. *)
let split_match_cases : type mode a b.
    (mode, a, b) Ctx.t ->
    (string option, a) Bwv.t ->
    (Whitespace.t list * wrapped_parse) list ->
    observation list list =
 fun ctx vars tms ->
  let module S = Monad.State (Bool) in
  let module LS = Monad.ListT (S) in
  let open Monad.Ops (LS) in
  let do_args (names : string option list) :
      (No.plus_omega, No.strict, No.plus_omega, No.nonstrict) parse located list =
    List.map
      (function
        | None -> locate_opt None (Placeholder [])
        | Some x -> locate_opt None (Ident ([ x ], [])))
      names in
  let rec go = function
    | [] ->
        let* higher = LS.lift S.get in
        let mapsto = if higher then Token.DblMapsto else Mapsto in
        let li, ri = (No.Interval.entire, No.Interval.entire) in
        let h = Hole { li; ri; stops = []; num = ref 0; ws = []; contents = None } in
        return [ tok mapsto; Term (locate_opt None h) ]
    | (_, Wrap tm) :: tms -> (
        match process vars tm with
        | { value = Synth rtm; loc } -> (
            let _, sty = Check.synth Kinetic ctx (locate_opt loc rtm) in
            match View.view_type sty "split" with
            | Canonical (_, Data { dim; constrs; _ }, _, _) ->
                let* () =
                  match D.compare_zero dim with
                  | Zero -> return ()
                  | Pos _ -> LS.lift (S.put true) in
                let* c, Dataconstr { ty; _ } = S.return (Bwd.to_list constrs) in
                let left_ok = No.le_refl No.plus_omega in
                let right_ok = No.le_refl No.plus_omega in
                let first =
                  Term
                    (List.fold_left
                       (fun fn arg -> locate_opt None (App { fn; arg; left_ok; right_ok }))
                       (locate_opt None (Constr (Constr.to_string c, [])))
                       (do_args (Term.pi_names ty))) in
                let* rest = go tms in
                if List.length rest = 2 then return (first :: rest)
                else return (first :: tok (Op ",") :: rest)
            | _ -> fatal (Invalid_split (`Term, "non-datatype")))
        | _ -> fatal (Nonsynthesizing "splitting term")) in
  fst (go tms false)

(* The output of 'echo', 'synth' and 'about' is not a diagnostic, so it isn't reported through the Reporter.  By default it is printed to stdout, followed by a blank line; a caller that uses stdout for something else, such as a language server, can replace this function to receive the output instead. *)
let echo_output : (PPrint.document -> unit) ref =
  ref (fun doc ->
      PPrint.ToChannel.pretty 1.0 (Display.columns ()) stdout doc;
      print_newline ();
      print_newline ())

(* Print the comments that came before the term in a "solve" or "split" command, which belong to the preceding ≔.  Since the printed term is meant to be inserted in place of the hole, we don't print any space or newlines before the first comment. *)
let pp_before_term (ws : Whitespace.t list) : PPrint.document =
  match Whitespace.normalize_no_blanks ws with
  | [] -> PPrint.empty
  | ws -> pp_ws ~space_before_starting_comment:0 `None ws

(* Most execution of commands we can do here, but there are a few things where we need to call out to the executable: noting when an effectual action like 'echo' is taken (for recording warnings in compiled files), loading another file, and recording a type theory option (whose accumulated value is per-file state belonging to the loader).  So this function takes a few callbacks as arguments. *)
let execute ~(action_taken : unit -> unit) ~(get_file : string -> Scope.trie)
    ~(declare_option : Options.t Asai.Range.located -> unit) (cmd : Command.t) :
    int option * (int * int * int) list =
  (match (Origin.current (), needs_interactive cmd) with
  | Top, true | File _, true -> fatal (Forbidden_interactive_command (to_string cmd))
  | _ -> ());
  match cmd with
  | Axiom { name; loc; parameters; ty = Wrap ty; _ } ->
      Global.run_command ~holes_allowed:(Ok ()) @@ fun () ->
      (match name with
      | [ str ] ->
          if Option.is_some (deg_of_name str) then
            fatal (Invalid_constant_name (name, Some "that's a degeneracy name"))
          else if List.mem_assoc str (Modal.Mode.all ()) then
            fatal (Invalid_constant_name (name, Some "that's a mode name"))
      | _ -> ());
      Scope.check_name name loc;
      let const = Scope.define ?loc name in
      let ty =
        lazy
          (let (Processed_tel (params, ctx, _)) = process_tel Emp parameters in
           Core.Command.Axiom_type { params; ty = process ctx ty }) in
      Core.Command.execute (Axiom { name = const; ty })
  | Def defs ->
      Global.run_command ~holes_allowed:(Ok ()) @@ fun () ->
      let cdefs =
        List.map
          (fun { name; loc; parameters; ty; tm = Wrap tm; _ } ->
            (match name with
            | [ str ] ->
                if Option.is_some (deg_of_name str) then
                  fatal (Invalid_constant_name (name, Some "that's a degeneracy name"))
                else if List.mem_assoc str (Modal.Mode.all ()) then
                  fatal (Invalid_constant_name (name, Some "that's a mode name"))
            | _ -> ());
            Scope.check_name name loc;
            ( lazy (Scope.define ?loc name),
              lazy
                (let (Processed_tel (params, ctx, _)) = process_tel Emp parameters in
                 match ty with
                 | Some (_, Wrap ty) ->
                     let ty = process ctx ty in
                     let tm = lazy (process ctx tm) in
                     Core.Command.Def_check { params; ty; tm }
                 | None -> (
                     match process ctx tm with
                     | { value = Synth tm; loc } -> Def_synth { params; tm = { value = tm; loc } }
                     | _ -> fatal (Nonsynthesizing "body of def without specified type"))) ))
          defs in
      Core.Command.execute (Def cdefs)
  | Echo { tm = Wrap tm; mode; number; _ } -> (
      let module Scope_and_ctx = struct
        type _ ctx_of_raw = Of_raw : ('mode, 'a, 'b) Ctx.t -> 'a ctx_of_raw

        type t =
          | Scope_and_ctx : (string option, 'a) Bwv.t * ('a Raw.check located -> 'a ctx_of_raw) -> t
      end in
      let open Scope_and_ctx in
      let Scope_and_ctx (vars, ctx), run =
        match number with
        | None ->
            ( Scope_and_ctx
                ( Bwv.Emp,
                  fun rtm ->
                    match Check.synth_mode rtm with
                    | Some (Wrap mode) -> Of_raw (Ctx.empty mode)
                    | None -> fatal (Non_mode_synthesizing (string_of_mode mode)) ),
              Global.run_command_then_undo ~holes_allowed:(Ok ()) )
        | Some number ->
            let num = Global.find_hole number in
            let (Found_hole { meta; instant; termctx; vars; _ }) = num in
            show_hole num;
            ( Scope_and_ctx (vars, fun _ -> Of_raw (Norm.eval_ctx termctx)),
              fun f ->
                Global.rewind_command_then_undo ~holes_allowed:(Ok ()) instant @@ fun () ->
                Global.with_owner_of meta f ) in
      run @@ fun () ->
      let rtm = process vars tm in
      action_taken ();
      match rtm.value with
      | Synth stm ->
          let (Of_raw ctx) = ctx rtm in
          (* The term is checked with internal readback, like any other term, so that the contexts of any metavariables it creates are not read back for display.  Only the results are read back for display. *)
          let ctm, ety = Check.synth Kinetic ctx { value = stm; loc = rtm.loc } in
          Readback.Displaying.run ~env:true @@ fun () ->
          let names = Names.of_ctx ctx in
          (* In "echo" and "about" mode we normalize the term.  In "about" mode, a bare zero-dimensional defined constant is displayed as its stored definition, and any other neutral as its potential value if it has one. *)
          (* The displayed term and its type are each limited to the display size. *)
          let utm, utm_truncated =
            budgeted (Display.size ()) @@ fun () ->
            match mode with
            | `Synth -> unparse names ctm No.Interval.entire No.Interval.entire
            | `Echo ->
                let etm = Norm.eval_term (Ctx.env ctx) ctm in
                unparse names (readback_at Kinetic ctx etm ety) No.Interval.entire
                  No.Interval.entire
            | `About -> (
                let etm = Norm.eval_term (Ctx.env ctx) ctm in
                match etm with
                (* A defined *zero-dimensional* constant is displayed as its stored case tree, which shows the definition as written rather than as it computes.  This is more informative when possible, since the readback of a potential value falls back to a neutral application spine wherever a match is stuck.  We require dimension zero so that a degeneracy of such a constant isn't shown as the undegenerated stored tree, which would be wrong. *)
                | Value.Neu { head = Value.Live (Const { name; ins }); args = Value.Emp; _ }
                  when Option.is_some (is_id_ins ins)
                       &&
                       match D.compare_zero (cod_left_ins ins) with
                       | Zero -> true
                       | Pos _ -> false -> (
                    match Global.find_const name with
                    | Definition { tm = `Defined tree; _ } ->
                        unparse Names.empty tree No.Interval.entire No.Interval.entire
                    | Definition { tm = `Axiom; _ } ->
                        unparse names (readback_at Kinetic ctx etm ety) No.Interval.entire
                          No.Interval.entire)
                (* Otherwise we read back the neutral's potential value, which displays a canonical type as its declaration and a comatch as itself.  If it has no potential value at all we show its normal form. *)
                | _ -> (
                    match readback_about ctx etm with
                    | Some tm -> unparse names tm No.Interval.entire No.Interval.entire
                    | None ->
                        unparse names (readback_at Kinetic ctx etm ety) No.Interval.entire
                          No.Interval.entire)) in
          let uty, uty_truncated =
            budgeted (Display.size ()) @@ fun () ->
            let bty = readback_at Kinetic ctx ety (Value.universe (Ctx.mode ctx) D.zero) in
            unparse names bty No.Interval.entire No.Interval.entire in
          if not (moribund ()) then
            !echo_output
              PPrint.(
                hang 2
                  (pp_complete_term (Wrap utm) `None
                  ^^ Print.pp_truncated utm_truncated
                  ^^ hardline
                  ^^ Token.pp Colon
                  ^^ blank 1
                  ^^ pp_complete_term (Wrap uty) `None
                  ^^ Print.pp_truncated uty_truncated
                  ^^ Print.pp_mode (Ctx.mode ctx)));
          (None, fun _ -> None)
      | _ -> fatal (Nonsynthesizing ("argument of " ^ string_of_mode mode)))
  | Notation { fixity; loc; pattern; head; args; _ } ->
      Global.run_command ~holes_allowed:(Error (to_string cmd)) @@ fun () ->
      let name = "«" ^ User.Pattern.to_string pattern ^ "»" in
      let notation_name = [ "notations"; name ] in
      Scope.check_name notation_name loc;
      let key =
        match head with
        | `Constr c -> `Constr (Constr.intern c, List.length args)
        | `Constant c -> (
            match Scope.lookup c with
            | Some c -> `Constant c
            | None -> fatal (Invalid_notation_head (String.concat "." c))) in
      let val_args =
        List.map
          (function
            | Notn_arg (x, _) -> User.Arg x
            | Notn_abs { binders; body = body, _; _ } -> User.Abs (List.map fst binders, body))
          args in
      (* Each variable of the pattern must be used exactly once in the definition, either as an argument (possibly the body of an abstraction) or as a variable bound by an abstraction.  First we collect all the variables used in the definition. *)
      let uses =
        List.fold_left
          (fun acc -> function
            | User.Arg x -> (x, `Arg) :: acc
            | Abs (xs, body) ->
                (body, `Arg) :: List.fold_right (fun x acc -> (x, `Binder) :: acc) xs acc)
          [] val_args in
      (* Then we collect all the variables from the pattern, raising errors in case of duplicates or variables not used or used more than once. *)
      let seen =
        List.fold_left
          (fun seen x ->
            if List.mem x seen then fatal (Duplicate_notation_variable x);
            match List.filter (fun (y, _) -> x = y) uses with
            | [ _ ] -> x :: seen
            | [] -> fatal (Unused_notation_variable x)
            | _ :: _ :: _ -> fatal (Notation_variable_used_twice x))
          []
          (List.concat_map User.Pattern.slot_names (User.Pattern.slots pattern)) in
      (* Finally, we raise errors for any variables used in the definition that were not declared in the pattern. *)
      (match List.filter (fun (x, _) -> not (List.mem x seen)) uses with
      | [] -> ()
      | _ :: _ as unbound -> fatal (Unbound_variable_in_notation (List.map fst unbound)));
      (* The variable of a typed binder must be bound by an abstraction, while its type must be an argument. *)
      List.iter
        (function
          | User.Pattern.Plain _ -> ()
          | Typed { names = Else (var, _); ty = Else (ty, _); _ } ->
              if List.assoc var uses <> `Binder then
                fatal (Invalid_notation_binder (`Typed_var_not_bound var));
              if List.assoc ty uses <> `Arg then
                fatal (Invalid_notation_binder (`Typed_type_bound ty)))
        (User.Pattern.slots pattern);
      (* The modality of each typed binder as written: either a placeholder, or a name along with all the modalities that it could denote (where the empty name denotes the identity modality of any mode). *)
      let written_modalities =
        List.filter_map
          (function
            | User.Pattern.Plain _ -> None
            | Typed { names = Else (var, _); modality; _ } -> (
                let m = process_modality modality in
                match modality_strings modality.value with
                | [ name ] when name = any_modality -> Some (var, `Any)
                | names -> (
                    match Modality.of_name_any m.value with
                    | Ok modalities -> Some (var, `Named (names, modalities))
                    | Error (`Not_found m) -> fatal ?loc:m.loc (Unknown_modality m.value)
                    | Error `Noncomposing ->
                        fatal ?loc:m.loc
                          (Noncomposing_modality
                             (String.concat (if Modality.one_char () then "" else " ") names)))))
          (User.Pattern.slots pattern) in
      (* If the head is a constant, each argument that is an abstraction must be given at a function-type with at least as many (0-dimensional) arguments as the variables it binds (if it has more, the body is itself a function).  We can't check a constructor this way, since its name doesn't determine its datatype.  This also tells us the actual modality of each typed binder, which its name might not determine since several generating modalities can share a name; we collect these in [argument_modalities]. *)
      let argument_modalities = ref [] in
      (match key with
      | `Constant c when List.exists User.is_abs val_args ->
          let (Definition { ty; mode; _ }) = Global.find_const c in
          let ctx = Ctx.empty mode in
          (* Whether a function-type has at least k 0-dimensional arguments, and if so the modalities of the first k of them, and if not how many it has. *)
          let rec arity k n modalities shape =
            if n >= k then `Enough (Bwd.to_list modalities)
            else
              match shape with
              | Arg_pi { dom = None; _ } -> `Higher
              | Arg_pi { dom = Some _; modality; cod } ->
                  arity k (n + 1) (Snoc (modalities, modality)) (cod ())
              | Arg_none -> `Only n in
          let rec go shape args =
            match (args, shape) with
            | [], _ -> ()
            | _ :: _, Arg_none ->
                if List.exists User.is_abs args then
                  fatal (Invalid_notation_binder (`Too_few_arguments (PConstant c)))
            | arg :: args, Arg_pi { dom; cod; _ } ->
                (match arg with
                | User.Arg _ -> ()
                | Abs (xs, body) -> (
                    let k = List.length xs in
                    let fail found =
                      fatal (Invalid_notation_binder (`Arg_arity (xs, body, PConstant c, k, found)))
                    in
                    (* An abstraction can't be a higher-dimensional argument, since we would have to synthesize its type to find the boundary of that argument, which can't be given in a notation. *)
                    let dom =
                      match dom with
                      | Some dom -> dom ()
                      | None ->
                          fatal
                            (Invalid_notation_binder (`Higher_abstraction (xs, body, PConstant c)))
                    in
                    match arity k 0 Emp dom with
                    | `Enough modalities ->
                        List.iter2
                          (fun x (Modality.Any m as modality) ->
                            match List.assoc_opt x written_modalities with
                            | Some (`Named (tm, modalities))
                              when not (List.exists (Modality.equal_any modality) modalities) ->
                                fatal
                                  (Invalid_notation_binder
                                     (`Arg_modality (x, tm, xs, body, PConstant c, Modality.name m)))
                            (* A placeholder means that a notation can be used with any modality, which is not the case for a constant. *)
                            | Some `Any ->
                                fatal
                                  (Invalid_notation_binder
                                     (`Placeholder_modality (x, PConstant c, Modality.name m)))
                            | Some (`Named _) ->
                                argument_modalities := (x, modality) :: !argument_modalities
                            | None -> ())
                          xs modalities
                    | (`Only _ | `Higher) as found -> fail found));
                go (cod ()) args in
          go (arg_shape_of_ty ctx (Norm.eval_term (Ctx.env ctx) ty)) val_args
      | _ -> ());
      let binder_modalities =
        List.map
          (fun (var, written) ->
            ( var,
              match (key, written) with
              | `Constant _, _ ->
                  User.Exactly
                    (List.assoc_opt var !argument_modalities
                    <|> Anomaly "missing modality of typed binder")
              (* A constructor has no known type to deduce a specific modality from.  Thus we don't allow one to be named either, since what the name denotes could depend on the mode. *)
              | `Constr _, `Any -> Any_modality
              | `Constr _, `Named ([], _) -> Any_identity
              | `Constr (c, _), `Named (names, _) ->
                  fatal (Invalid_notation_binder (`Named_modality (var, names, PConstr c))) ))
          written_modalities in
      let user =
        User { id = User.Id.make (); name; fixity; pattern; key; val_args; binder_modalities } in
      let shadow = Scope.define_notation user ?loc notation_name in
      List.iter
        (fun key ->
          let keyname =
            match key with
            | `Constr (c, _) -> Constr.to_string c ^ "."
            | `Constant c -> String.concat "." (Scope.name_of c) in
          emit (Head_already_has_notation keyname))
        shadow;
      (None, fun _ -> Some (Notation_defined name))
  | Import { export; origin; op; _ } ->
      Global.run_command ~holes_allowed:(Error (to_string cmd)) @@ fun () ->
      let trie =
        match origin with
        | `File file ->
            if FilePath.check_extension file "ny" then emit (Library_has_extension file);
            let file = FilePath.add_extension file "ny" in
            get_file file
        | `Path path -> Trie.find_subtree path (Scope.get_visible ()) in
      let trie =
        match op with
        | Some (_, op) -> Scope.Mod.modify (process_modifier op) trie
        | None -> trie in
      if export then Scope.include_subtree ([], trie) else Scope.import_subtree ([], trie);
      (None, fun _ -> None)
  | Chdir { dir; _ } ->
      let newdir = Effect.perform (Chdir dir) in
      emit (Directory_changed newdir);
      (None, [])
  | Solve data ->
      let (Found_hole { instant; _ } as found) = Global.find_hole data.number in
      Global.rewind_command ~holes_allowed:(Ok ()) instant @@ fun () ->
      let (Global.Found_hole { meta; instant = _; termctx; ty; status; vars; beingdefined; _ }) =
        found in
      let (Wrap tm) = data.tm in
      let ptm = process vars tm in
      (* We set the hole location offset to the start of the text supplied by the user, so that ProofGeneral can create hole overlays in the right places when solving a hole and creating new holes.  If it isn't reformatting, ProofGeneral inserts that text verbatim, including any whitespace and comments before the term, so the offset is not necessarily the start of the term itself.  Instead, the text starts after the single space that ProofGeneral puts after the ≔, or directly at the term if there isn't even that space. *)
      let tmloc = ptm.loc <|> Anomaly "missing location in solve" in
      let offset = min (end_offset data.coloneqloc + 1) (begin_offset tmloc) in
      (* Now we typecheck the supplied term, in an occurrence-analysis scope with the set of constants that were being defined when the hole was created, and record the resulting recursion verdict on the metavariable so that it can be chased by the window checks of datatypes whose constructor types contained this hole. *)
      let ctx = Norm.eval_ctx termctx in
      let ety = Norm.eval_term (Ctx.env ctx) ty in
      (* The metavariables created, such as by let-bindings, have the same owner as the hole. *)
      let ctm, recursion =
        Global.with_owner_of meta @@ fun () ->
        Recursion.run ~beingdefined @@ fun () ->
        Recursion.scope @@ fun () -> Check.check status ctx ptm ety in
      Global.set_meta meta ~recursion ctm;
      (* Whether the term needs parentheses was decided when parsing it. *)
      if data.parenthesized then data.tm <- Wrap (parenthesize tm);
      (Some offset, fun h -> Some (Code.Hole_solved h))
  | Split data ->
      let (Found_hole { instant; termctx; ty; vars; _ }) = Global.find_hole data.number in
      Global.rewind_command ~holes_allowed:(Ok ()) instant @@ fun () ->
      (* We have to generate a bunch of holes, possibly in different tightness intervals. *)
      let hole li ri =
        locate_opt None (Hole { li; ri; stops = []; num = ref (-1); ws = []; contents = None })
      in
      let ehole = hole No.Interval.entire No.Interval.entire in
      let ctx = Norm.eval_ctx termctx in
      let _, names = Names.uniquify_vars (Term.hole_vars termctx vars) in
      let names = Names.of_uniquified_vars names in
      let term =
        match data.tms with
        | [ (_, Wrap { value = Placeholder _; _ }) ] -> (
            let ety = Norm.eval_term (Ctx.env ctx) ty in
            match View.view_type ety "split" with
            | Canonical (_, Pi { doms; _ }, _, _) ->
                let dim = CubeOf.dim doms in
                let cube, mapsto, notn =
                  match D.compare_zero dim with
                  | Zero -> (`Normal, Token.Mapsto, Builtins.abs)
                  | Pos _ -> (`Cube, Token.DblMapsto, Builtins.cubeabs) in
                (* Uniquify the variable names relative to the context *)
                let names = ref (Wrap names : Names.wrapped) in
                let xs =
                  Mbwd.map
                    (fun x ->
                      let (Wrap old_names) = !names in
                      let x, new_names = Names.add_cube dim old_names x in
                      names := Wrap new_names;
                      x)
                    (Domvars.get_pi_vars ctx cube Emp ety) in
                let vars =
                  unparse_abs
                    (Bwd.map (fun x -> (x, `Explicit)) xs)
                    { strictness = No.Nonstrict; endpoint = No.minus_omega }
                    (No.minusomega_le No.plus_omega) No.minusomegaplusone_lt_plusomega in
                locate_opt None
                @@ infix ~notn ~first:vars
                     ~inner:(Single (Left (mapsto, ([], None))))
                     ~last:(hole (interval_right notn) No.Interval.entire)
                     ~left_ok:No.minusomega_lt_minusomegaplusone
                     ~right_ok:No.minusomega_lt_minusomegaplusone
            | Canonical (_, Codata { eta; fields; _ }, ins, _) -> (
                let m = cod_left_ins ins in
                let do_field : type a n et.
                    (_ * a * D.zero * n * et) Term.CodatafieldAbwd.entry ->
                    (string * string list) list ->
                    (string * string list) list =
                 fun (Term.CodatafieldAbwd.Entry (fld, Codatafield (_, _, _, cdf))) acc ->
                  match cdf with
                  | Lower _ -> (Field.to_string fld, []) :: acc
                  | Higher _ ->
                      let i = Field.dim fld in
                      let pbijs = List.of_seq (all_pbij_between m i) in
                      List.fold_right
                        (fun (Pbij_between pbij) acc ->
                          (Field.to_string fld, strings_of_pbij pbij) :: acc)
                        pbijs acc in
                let fields = Bwd.fold_right do_field fields [] in
                match eta with
                | Eta ->
                    let inner =
                      Multiple
                        ( Left (LParen, ([], None)),
                          Bwd_extra.intersperse (tok (Op ","))
                            (Bwd_extra.of_list_map
                               (fun (fld, pbij) ->
                                 if List.length pbij > 0 then
                                   fatal (Anomaly "record type has higher field");
                                 Term
                                   (locate_opt None
                                      (infix ~notn:Builtins.coloneq
                                         ~first:(locate_opt None (Ident ([ fld ], [])))
                                         ~inner:(Single (Left (Coloneq, ([], None))))
                                         ~last:ehole ~left_ok:(No.le_refl No.minus_omega)
                                         ~right_ok:(No.le_refl No.minus_omega))))
                               fields),
                          Left (RParen, ([], None)) ) in
                    locate_opt None @@ outfix ~notn:parens ~inner
                | Noeta ->
                    let mapsto =
                      match D.compare_zero m with
                      | Zero -> Token.Mapsto
                      | Pos _ -> Token.DblMapsto in
                    let inner =
                      Multiple
                        ( Left (LBracket, ([], None)),
                          List.fold_left
                            (fun acc (fld, pbij) ->
                              acc
                              <: tok (Op "|")
                              <: Term (locate_opt None (Field (fld, pbij, [])))
                              <: tok mapsto
                              <: Term ehole)
                            Emp fields,
                          Left (RBracket, ([], None)) ) in
                    locate_opt None @@ outfix ~notn:Builtins.comatch ~inner)
            | Canonical (_, Data { constrs = Snoc (Emp, (constr, Dataconstr { ty; _ })); _ }, _, _)
              ->
                let nargs = List.length (Term.pi_names ty) in
                unparse_spine names (`Constr constr)
                  (Bwd.init nargs (fun _ -> unparser_of_fn { unparse = (fun li ri -> hole li ri) }))
                  No.Interval.entire No.Interval.entire
            | Canonical (_, Data { constrs = Emp; _ }, _, _) ->
                fatal (Invalid_split (`Goal, "empty datatype"))
            | Canonical (_, Data { constrs = Snoc (Snoc (_, _), _); _ }, _, _) ->
                fatal (Invalid_split (`Goal, "datatype with multiple constructors"))
            | Canonical (_, UU _, _, _) -> fatal (Invalid_split (`Goal, "universe"))
            | Neutral _ -> fatal (Invalid_split (`Goal, "neutral")))
        | _ ->
            let tok t : observation = Token (t, ([], None)) in
            let comma_tms =
              List.tl
                (let open Monad.Ops (Monad.List) in
                 let* wscomma, Wrap tm = data.tms in
                 [ Token (Op ",", (wscomma, None)); Term tm ]) in
            (* We have a list of terms and we need to produce a multiple match.  We use a list monad to produce all possible combinations of constructors for all the types of all the terms, with a boolean state outside the list to track, whether it contains any higher-dimensional matches and thus should use a ⤇ instead of a ↦.  And we use a Names state *inside* the list to uniquify variables separately in each branch. *)
            let module HigherBranch = Monad.State (Bool) in
            let module Branches = Monad.ListT (HigherBranch) in
            let module NameBranches =
              Monad.StateT
                (Branches)
                (struct
                  type t = Names.wrapped
                end) in
            let open Monad.Ops (NameBranches) in
            let rec constr_args : type n k.
                n Names.t ->
                k D.t ->
                Variables.hints list ->
                ?acc:unparser Bwd.t ->
                string option list ->
                unparser Bwd.t * Names.wrapped =
             fun names dim hints ?(acc = Emp) -> function
               | [] -> (acc, Wrap names)
               | x :: args ->
                   (* If the argument is anonymous, use any display hints from its type. *)
                   let hint, hints =
                     match hints with
                     | [] -> (Variables.no_hints, [])
                     | h :: hs -> (h, hs) in
                   let name =
                     match x with
                     | Some x -> `Named x
                     | None -> `Anon hint in
                   let x, names = Names.add_cube dim names name in
                   constr_args names dim hints
                     ~acc:(Snoc (acc, unparser_of_fn { unparse = (fun _ _ -> unparse_var x) }))
                     args in
            let rec go = function
              | [] ->
                  let* higher = NameBranches.stateless (Branches.lift HigherBranch.get) in
                  let mapsto = if higher then Token.DblMapsto else Mapsto in
                  return [ tok mapsto; Term ehole ]
              | (_, Wrap tm) :: tms -> (
                  match process vars tm with
                  | { value = Synth rtm; loc } -> (
                      let _, sty = Check.synth Kinetic ctx (locate_opt loc rtm) in
                      match View.view_type sty "split" with
                      | Canonical (_, Data { dim; constrs; _ }, _, _) ->
                          let* () =
                            match D.compare_zero dim with
                            | Zero -> return ()
                            | Pos _ ->
                                NameBranches.stateless (Branches.lift (HigherBranch.put true)) in
                          let* c, Dataconstr { env; ty; fnty = _ } =
                            NameBranches.stateless (HigherBranch.return (Bwd.to_list constrs)) in
                          let* (Wrap names) = NameBranches.get in
                          let arg_hints =
                            Reporter.discard_errors ~fallback:(fun () -> Emp) @@ fun () ->
                            Domvars.constr_arg_hints ctx env ty in
                          let cargs, newnames =
                            constr_args names dim (Bwd.to_list arg_hints) (Term.pi_names ty) in
                          let* () = NameBranches.put newnames in
                          let first =
                            Term
                              (unparse_spine names (`Constr c) cargs No.Interval.entire
                                 No.Interval.entire) in
                          let* rest = go tms in
                          if List.length rest = 2 then return (first :: rest)
                          else return (first :: tok (Op ",") :: rest)
                      | _ -> fatal (Invalid_split (`Term, "non-datatype")))
                  | _ -> fatal (Nonsynthesizing "splitting term")) in
            let lines, _ = go data.tms (Wrap names) false in
            locate_opt None
            @@ outfix ~notn:Builtins.implicit_mtch
                 ~inner:
                   (Multiple
                      ( Left (Match, ([], None)),
                        Emp
                        <@ comma_tms
                        <: tok LBracket
                        <@ List.flatten (List.map (fun (line, _) -> tok (Op "|") :: line) lines),
                        Left (RBracket, ([], None)) )) in
      let buf = Buffer.create 10 in
      let s = Display.get () in
      Display.run ~init:{ s with holes = `Without_number } @@ fun () ->
      PPrint.(ToBuffer.pretty 1.0 (Display.columns ()) buf (pp_complete_term (Wrap term) `None));
      let content = Buffer.contents buf in
      let ptm = TermParse.Term.(final (parse (`String { title = None; content }))) in
      let disp = Display.get () in
      Display.run ~init:{ disp with holes = `Without_number } @@ fun () ->
      data.printed_term <- PPrint.(pp_before_term data.wscoloneq ^^ pp_complete_term ptm `None);
      (None, fun _ -> Some (Code.Split_term data.printed_term))
  | Show { what; _ } ->
      action_taken ();
      (match what with
      | `Hole (_, number) -> show_hole (Global.find_hole number)
      | `Holes -> (
          match Global.all_holes () with
          | Emp -> emit No_open_holes
          | holes -> Mbwd.miter (fun [ h ] -> show_hole h) [ holes ]));
      (None, [])
  | Display { what; _ } ->
      (match what with
      | `Chars (_, chars, _) ->
          let chars = Display.modify_chars chars in
          emit (Display_set ("chars", Display.to_string (chars :> Display.values)))
      | `Implicits (_, im, _) ->
          let im = Display.modify_implicits im in
          emit (Display_set ("implicits", Display.to_string (im :> Display.values)))
      | `Notations (_, nt, _) ->
          let nt = Display.modify_notations nt in
          emit (Display_set ("notations", Display.to_string (nt :> Display.values)))
      | `Modes (_, md, _) ->
          let md = Display.modify_modes md in
          emit (Display_set ("modes", Display.to_string (md :> Display.values)))
      | `Lets (_, lets, _) ->
          let lets = Display.modify_lets lets in
          emit (Display_set ("let", Display.string_of_lets lets))
      | `Unique_keys (_, _, uk, _) ->
          let uk = Display.modify_unique_keys uk in
          emit (Display_set ("unique keys", Display.to_string (uk :> Display.values)))
      | `Degeneracy_names (_, _, number, _) ->
          Display.modify (fun s -> { s with degeneracy_names = number });
          emit (Display_set ("degeneracy names", string_of_int number))
      | `Size (_, size, _) ->
          Display.modify (fun s -> { s with size });
          emit (Display_set ("size", Option.fold ~none:"∞" ~some:string_of_int size))
      | `Variables (_, xs) ->
          let variables = List.map (fun (_, x, _) -> x) xs in
          Display.modify (fun s -> { s with variables });
          emit (Display_set ("variables", String.concat "," variables)));
      (None, [])
  | Option { loc; first; rest; _ } ->
      (* This fixes the type theory, so it isn't undoable: the only way to change the type theory is to restart Narya. *)
      (* There can be any number of "parametric" settings, each adding a direction, and at most one other setting ("modal", "dtt", or "guarded"), since those all specify the mode theory.  The "parametric" settings are interpreted first, so that a "discrete" clause can refer to the directions they declare. *)
      let settings = first :: List.map snd rest in
      let parametrics, others =
        List.partition
          (fun (x : option_setting located) ->
            match x.value with
            | Parametric _ -> true
            | Modal _ | Dtt _ | Guarded _ -> false)
          settings in
      (match others with
      | { loc = loc1; _ } :: { loc = loc2; _ } :: _ ->
          fatal
            ~extra_remarks:[ locate_opt loc1 (Asai.Diagnostic.text "first clause") ]
            ?loc:loc2 Option_clause_conflict
      | _ -> ());
      declare_option
        (locate loc (List.fold_left interpret_option Options.defaults (parametrics @ others)));
      (None, [])
  | Undo { count; _ } -> (
      match Origin.undo ~count () with
      | `Ok ->
          emit (Commands_undone count);
          (None, [])
      | `No_past -> fatal Not_enough_to_undo
      | `Not_interactive -> fatal (Forbidden_interactive_command "undo"))
  | Section { prefix; _ } ->
      Global.run_command ~holes_allowed:(Error (to_string cmd)) @@ fun () ->
      Scope.start_section prefix;
      (None, fun _ -> Some (Section_opened prefix))
  | Fmt _ -> (None, [])
  | End _ -> (
      Global.run_command ~holes_allowed:(Error (to_string cmd)) @@ fun () ->
      match Scope.end_section () with
      | Some prefix -> (None, fun _ -> Some (Section_closed prefix))
      | None -> fatal No_such_section)
  | Quit _ -> fatal (Quit None)
  | Bof _ -> (None, [])
  | Eof -> fatal (Anomaly "EOF cannot be executed")

let tightness_of_fixity : type left tight right. (left, tight, right) fixity -> string option =
  function
  | Infix tight
  | Infixl tight
  | Infixr tight
  | Prefix tight
  | Prefixr tight
  | Postfix tight
  | Postfixl tight -> Some (No.to_string tight)
  | Outfix -> None

let rec pp_parameters : type p.
    Whitespace.t list -> p Parameter.t list -> PPrint.document * Whitespace.t list =
 fun prews params ->
  let open PPrint in
  match params with
  | [] -> (empty, prews)
  | p :: params ->
      let ppp, wsrparen = Parameter.pp (Some prews) p in
      let pparams, wparams = pp_parameters wsrparen params in
      (ppp ^^ pparams, wparams)

let rec pp_defs :
    Token.t ->
    Whitespace.t list option ->
    def list ->
    PPrint.document ->
    PPrint.document * Whitespace.t list =
 fun tok prews defs accum ->
  let open PPrint in
  match defs with
  | [] -> (accum, Option.fold ~some:(fun x -> x) ~none:[] prews)
  | { wsdef; name; loc = _; wsname; parameters; ty; wscoloneq; tm = Wrap tm } :: defs ->
      let prews =
        match tok with
        | And -> Option.fold ~some:(Whitespace.normalize 2) ~none:[ `Newlines 2 ] prews
        | _ -> Option.value ~default:[] prews in
      let accum_prews = accum ^^ pp_ws `None prews in
      let pparams, wparams = pp_parameters wsname parameters in
      (* The type is always displayed in term mode, with a wrapping break allowed before the colon. *)
      let gty, wty =
        match ty with
        | Some (wscolon, Wrap ty) ->
            let pty, wty = pp_term ty in
            (pp_ws `Break wparams ^^ Token.pp Colon ^^ pp_ws `Nobreak wscolon ^^ group pty, wty)
        | None -> (empty, wparams) in
      let params_and_ty =
        group
          (hang 2
             (Token.pp tok
             ^^ pp_ws `Nobreak wsdef
             ^^ utf8string (String.concat "." name)
             ^^ group pparams
             ^^ gty)) in
      let coloneq = Token.pp Coloneq ^^ pp_ws `Nobreak wscoloneq in
      if is_case tm then
        (* If the term is a case tree, we display it in case mode.  In this case, the principal breaking points are those in the term's case tree, and we group its "intro" with the def and type. *)
        let itm, ptm, wtm = pp_case (`Nontrivial wscoloneq) tm in
        pp_defs And (Some wtm) defs
          (accum_prews
          ^^ group
               (group
                  (params_and_ty
                  ^^ nest 2 (pp_ws `Break wty ^^ group (coloneq ^^ group (hang 2 itm))))
               ^^ ptm))
      else
        (* If the term is not a case tree, then we display it in term mode, and the principal breaking points are before the colon (if any), before the coloneq, and before the "in" (though that will be rare, since "in" is so short). *)
        let ptm, wtm = pp_term tm in
        pp_defs And (Some wtm) defs
          (accum_prews
          ^^ group (params_and_ty ^^ nest 2 (pp_ws `Break wty ^^ coloneq ^^ group (hang 2 ptm))))

(* We only print commands that can appear in source files or for which ProofGeneral may need reformatting info (e.g. solve). *)
let pp_command : t -> PPrint.document * Whitespace.t list =
 fun cmd ->
  let open PPrint in
  let rec go cmd =
    let indent = Scope.count_sections () * 2 in
    match cmd with
    | Axiom { wsaxiom; name; loc = _; wsname; parameters; wscolon; ty = Wrap ty } ->
        let pparams, wparams = pp_parameters wsname parameters in
        let ty, rest = split_ending_whitespace ty in
        ( indent,
          group
            (hang 2
               (Token.pp Axiom
               ^^ pp_ws `Nobreak wsaxiom
               ^^ utf8string (String.concat "." name)
               ^^ pparams
               ^^ pp_ws `Break wparams
               ^^ Token.pp Colon
               ^^ pp_ws `Nobreak wscolon
               ^^ pp_complete_term (Wrap ty) `None)),
          rest )
    | Def defs ->
        let doc, ws = pp_defs Def None defs empty in
        (indent, doc, ws)
    | Echo { wsecho; number; wsin; wsnumber; tm = Wrap tm; mode } ->
        let tm, rest = split_ending_whitespace tm in
        (* The holes in such a command are discarded when it finishes, so we don't label them with their numbers, which would tell ProofGeneral that they can be solved. *)
        let disp = Display.get () in
        let ptm =
          Display.run ~init:{ disp with holes = `Without_number } @@ fun () ->
          pp_complete_term (Wrap tm) `None in
        ( indent,
          Token.pp
            (match mode with
            | `Echo -> Echo
            | `Synth -> Synth
            | `About -> About)
          ^^ pp_ws `Nobreak wsecho
          ^^ optional
               (fun n ->
                 Token.pp In
                 ^^ pp_ws `Nobreak wsin
                 ^^ string (string_of_int n)
                 ^^ pp_ws `Nobreak wsnumber)
               number
          ^^ align (hang 2 ptm),
          rest )
    | Notation
        {
          fixity;
          wsnotation;
          wslparen;
          wstight;
          wsellipsis;
          loc = _;
          wsrparen;
          pattern;
          wscoloneq;
          head;
          wshead;
          args;
        } ->
        let pp_arg = function
          | Notn_arg (x, ws) -> (utf8string x, ws)
          | Notn_abs { wslparen; binders; wsmapsto; body = body, wsbody; wsrparen } ->
              let pbinders, wbinders =
                List.fold_left
                  (fun (acc, prews) (x, ws) ->
                    (acc ^^ optional (pp_ws `Break) prews ^^ utf8string x, Some ws))
                  (empty, None) binders in
              let wbinders = Option.value wbinders ~default:[] in
              ( group
                  (Token.pp LParen
                  ^^ pp_ws `None wslparen
                  ^^ group pbinders
                  ^^ pp_ws `Break wbinders
                  ^^ Token.pp Mapsto
                  ^^ pp_ws `Break wsmapsto
                  ^^ utf8string body
                  ^^ pp_ws `None wsbody
                  ^^ Token.pp RParen),
                wsrparen ) in
        let pargs, rest =
          match split_last args with
          | None ->
              let wshead, rest = Whitespace.split wshead in
              (pp_ws `None wshead, rest)
          | Some (args, last) ->
              let plast, wslast = pp_arg last in
              let wslast, rest = Whitespace.split wslast in
              (* We "flow" the arguments of the head. *)
              let pargs, wargs =
                List.fold_left
                  (fun (acc, prews) arg ->
                    let parg, wsarg = pp_arg arg in
                    (acc ^^ group (pp_ws `Break prews ^^ parg), wsarg))
                  (empty, wshead) args in
              (pargs ^^ group (pp_ws `Break wargs ^^ plast) ^^ pp_ws `None wslast, rest) in
        let ppat, wpat = User.pp_pattern pattern in
        let notn_tight, ws =
          match tightness_of_fixity fixity with
          | Some str ->
              ( pp_ws `None wsnotation
                ^^ Token.pp LParen
                ^^ pp_ws `None wslparen
                ^^ string str
                ^^ pp_ws `None wstight
                ^^ Token.pp RParen,
                wsrparen )
          | None -> (empty, wsnotation) in
        ( indent,
          hang 2
            (Token.pp Notation
            ^^ notn_tight
            ^^ group
                 (group
                    (pp_ws `Break ws
                    ^^ (match fixity with
                      | Infixl _ | Postfixl _ -> Token.pp Ellipsis ^^ pp_ws `Nobreak wsellipsis
                      | _ -> empty)
                    ^^ group (hang 2 ppat))
                 ^^ (match fixity with
                   | Infixr _ | Prefixr _ ->
                       pp_ws `Nobreak wpat ^^ Token.pp Ellipsis ^^ pp_ws `Break wsellipsis
                   | _ -> pp_ws `Break wpat)
                 ^^ Token.pp Coloneq
                 ^^ pp_ws `Nobreak wscoloneq
                 ^^ group
                      (hang 2
                         ((match head with
                            | `Constr c -> pp_constr c
                            | `Constant c -> utf8string (String.concat "." c))
                         ^^ pargs)))),
          rest )
    | Import { wsimport; export; origin; wsorigin; op } ->
        let op, rest =
          match op with
          | None ->
              let ws, rest = Whitespace.split wsorigin in
              (pp_ws `None ws, rest)
          | Some (wsbar, op) ->
              let pmod, wmod = pp_modifier op in
              let ws, rest = Whitespace.split wmod in
              ( pp_ws `Break wsorigin
                ^^ Token.pp (Op "|")
                ^^ pp_ws `Nobreak wsbar
                ^^ pmod
                ^^ pp_ws `None ws,
                rest ) in
        ( indent,
          group
            (nest 2
               (Token.pp (if export then Export else Import)
               ^^ pp_ws `Nobreak wsimport
               ^^ (match origin with
                 | `File file -> dquotes (utf8string file)
                 | `Path [] -> Token.pp Dot
                 | `Path path -> utf8string (String.concat "." path))
               ^^ op)),
          rest )
    | Chdir { wschdir; dir; wsdir } ->
        let ws, rest = Whitespace.split wsdir in
        ( indent,
          Token.pp Chdir ^^ pp_ws `Nobreak wschdir ^^ dquotes (utf8string dir) ^^ pp_ws `None ws,
          rest )
    | Solve { column; wscoloneq; tm; _ } ->
        let (Wrap tm) = tm in
        (* We (mis)use pretty-printing of a solve *command* to actually just reformat the solving *term*.  This is appropriate since "solve" should never appear in a source file, and when it's called from ProofGeneral, PG knows that the reformatted return is the new string to insert at the hole location. *)
        let tm, rest = split_ending_whitespace tm in
        (* When called from ProofGeneral, the 'column' is the column number of the hole, so the reformatted term should "start at that indentation".  The best way I've thought of so far to mimic that effect is to reduce the margin by that amount, and then add extra indentation to each new line on the ProofGeneral end.  Also, section indents should be ignored when printing solve terms. *)
        (0, nest column (pp_before_term wscoloneq ^^ pp_complete_term (Wrap tm) `None), rest)
    | Split data ->
        (* Same with split, except here we've already done the printing.  If we split on the goal, then the new term replaces the placeholder, so it should be followed by any comments that followed that. *)
        let rest =
          match data.tms with
          | [ (_, Wrap { value = Placeholder ws; _ }) ] -> ws
          | _ -> [] in
        (0, data.printed_term, rest)
    (* Unlike "display", "option" commands belong in source files, so they have to be reformatted faithfully.  We print the words exactly as they were parsed, each followed by its own whitespace, with the whitespace of the very last word split off and returned for the next command. *)
    | Option { wsoption; first; rest; loc = _ } ->
        (* The parentheses bind tightly to the words just inside them, and each comma to the word just before it; the whitespace that follows an opening parenthesis or a comma is stored with the word after it, so we pair each word's document with the whitespace introducing the *next* one. *)
        let pp_parens (p : option_parens) =
          let n = List.length p.clauses in
          List.concat
            (List.mapi
               (fun i (c : option_clause located) ->
                 let closing, wsclosing =
                   if i = n - 1 then (Token.pp RParen, p.wsrparen)
                   else (Token.pp (Op ","), (List.nth p.clauses (i + 1)).value.wscomma) in
                 let label =
                   match c.value.label with
                   | None -> []
                   | Some { label_words; qualified; wscoloneq } ->
                       let pp_word (w, ws) = (utf8string w.value, ws) in
                       let pp_qualified (q : option_qualified) =
                         let modality, wsmodality = q.modality in
                         let tgt, wstgt = q.tgt in
                         [
                           ( Token.pp LParen ^^ pp_ws `None q.wslparenq ^^ utf8string modality.value,
                             wsmodality );
                           (Token.pp Colon, q.wscolon);
                           pp_word q.src;
                           (Token.pp Arrow, q.wsarrow);
                           ( utf8string tgt.value ^^ pp_ws `None wstgt ^^ Token.pp RParen,
                             q.wsrparenq );
                         ] in
                       List.map pp_word label_words
                       @ Option.fold ~none:[] ~some:pp_qualified qualified
                       @ [ (Token.pp Coloneq, wscoloneq) ] in
                 let m = List.length c.value.words in
                 let words =
                   List.mapi
                     (fun j (w, ws) ->
                       if j = m - 1 then (utf8string w.value ^^ pp_ws `None ws ^^ closing, wsclosing)
                       else (utf8string w.value, ws))
                     c.value.words in
                 (* The opening parenthesis prefixes the very first word inside it. *)
                 match label @ words with
                 | (d, ws) :: rest when i = 0 ->
                     (Token.pp LParen ^^ pp_ws `None p.wslparen ^^ d, ws) :: rest
                 | items -> items)
               p.clauses) in
        (* The words of one setting, beginning with the "option" or "and" that introduces it. *)
        let items tok wstok args =
          match args with
          | Parametric { wsparametric; letter; wsletter; names; wscoloneq; arity; wsarity; flags }
            ->
              let pnames = Option.fold ~none:[] ~some:pp_parens names in
              let pflags = Option.fold ~none:[] ~some:pp_parens flags in
              [ (Token.pp tok, wstok); (utf8string "parametric", wsparametric) ]
              @ ((utf8string letter.value, wsletter) :: pnames)
              @ ((Token.pp Coloneq, wscoloneq) :: (utf8string arity.value, wsarity) :: pflags)
          | Modal { wsmodal; wscoloneq; theory; fields } ->
              [ (Token.pp tok, wstok); (utf8string "modal", wsmodal) ]
              @ (Token.pp Coloneq, wscoloneq)
                :: List.map (fun (w, ws) -> (utf8string w, ws)) theory.value
              @ Option.fold ~none:[] ~some:pp_parens fields
          | Dtt { wsdtt } -> [ (Token.pp tok, wstok); (utf8string "dtt", wsdtt) ]
          | Guarded { wsguarded } -> [ (Token.pp tok, wstok); (utf8string "guarded", wsguarded) ]
        in
        let rec go = function
          | [] -> (empty, [])
          | [ (d, ws) ] ->
              let ws, rest = Whitespace.split ws in
              (d ^^ pp_ws `None ws, rest)
          | (d, ws) :: items ->
              let doc, rest = go items in
              (d ^^ pp_ws `Nobreak ws ^^ doc, rest) in
        (* Each "and" begins a new line. *)
        let rec all doc first_items = function
          | [] ->
              let d, rest = go first_items in
              (doc ^^ group (nest 2 d), rest)
          | (wsand, setting) :: more ->
              let d, ws = go first_items in
              all
                (doc ^^ group (nest 2 d) ^^ pp_ws `Hard (Whitespace.normalize_no_blanks ws))
                (items And wsand setting.value) more in
        let doc, rest = all empty (items Option wsoption first.value) rest in
        (indent, doc, rest)
    | Section { wssection; prefix; wsprefix; wscoloneq } ->
        let ws, rest = Whitespace.split wscoloneq in
        (* Since we pp a command *after* executing it, the indent is too large for the 'section' command. *)
        ( indent - 2,
          Token.pp Section
          ^^ pp_ws `Nobreak wssection
          ^^ utf8string (String.concat "." prefix)
          ^^ pp_ws `Nobreak wsprefix
          ^^ Token.pp Coloneq
          ^^ pp_ws `None ws,
          rest )
    | Fmt { instant; cmd; _ } ->
        (* We ignore the whitespace in the fmt command itself, since its purpose is to pretty-print the argument command.  We also ignore the current indent, since the recursive call takes place in the past and therefore will use the correct indentation for the past. *)
        Origin.rewind_command instant @@ fun () -> go cmd
    | End { wsend } ->
        let ws, rest = Whitespace.split wsend in
        (indent, Token.pp End ^^ pp_ws `None ws, rest)
    | Quit ws -> (indent, empty, ws)
    | Bof ws -> (indent, empty, ws)
    | Eof -> (indent, empty, [])
    (* These commands can't appear in a source file, and ProofGeneral doesn't need any reformatting info from them, so we display nothing.  In fact, in the case of Undo, PG uses this emptiness to determine that it should not replace any command in the buffer. *)
    | Show _ | Display _ | Undo _ -> (indent, empty, []) in
  (* Indent when inside of sections. *)
  let indent, doc, ws = go cmd in
  (* "nest" only has effect *after* linebreaks, so we have to separately indent the first line. *)
  (nest indent (blank indent ^^ doc), ws)

let parenthesized : t -> bool = function
  | Solve data -> data.parenthesized
  | _ -> false
