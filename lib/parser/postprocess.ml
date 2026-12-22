open Bwd
open Util
open Perhaps
open Dim
open Core
open Raw
open Reporter
open Asai.Range
open Notation
open Modalities
open Monad.Ops (Monad.Maybe)
module StringMap = Map.Make (String)

(* An alias for Notation.args, so we can still reach it where the local parameter [args] shadows it. *)
let notation_args = args

(* Process a term into a list of strings, to be a multi-word attribute *)
let strings_of_term : type ls lt rs rt. (ls, lt, rs, rt) parse -> string list =
 fun tm ->
  let rec go : type ls lt rs rt. string list -> (ls, lt, rs, rt) parse -> string list =
   fun strs -> function
     | Ident ([ str ], _) -> str :: strs
     | App { fn; arg = { value = Ident ([ str ], _); _ }; _ } -> go (str :: strs) fn.value
     | _ -> fatal Unrecognized_attribute in
  go [] tm

(* We define these here so we can refer to them in parsing implicit and nullary applications and in getting patterns.  Note that parentheses are primarily parsed, processed, and printed along with tuples, since their notation overlaps; but are also used as sub-notations in many other notations.  *)

type (_, _, _) identity +=
  | Parens : (closed, No.plus_omega, closed) identity
  | Braces : (closed, No.plus_omega, closed) identity
  | Dot : (closed, No.plus_omega, closed) identity
  | (* The marker "⋯" of a subterm omitted from display, such as one too deep to fit in the display size, is parsed only to give an error.  It is defined in builtins.ml, but we declare its identity here so that the unparser can produce it. *)
      Omitted :
      (closed, No.plus_omega, closed) identity
  | (* AscVar is defined (parsed and printed) in builtins.ml, but we declare its identity here so that process_apply can recognize a modal ascription "(x :f| _)" used as the head of a field projection. *)
      AscVar :
      (closed, No.plus_omega, closed) identity

let parens : (closed, No.plus_omega, closed) notation = (Parens, Outfix)
let braces : (closed, No.plus_omega, closed) notation = (Braces, Outfix)
let dot : (closed, No.plus_omega, closed) notation = (Dot, Outfix)
let omitted : (closed, No.plus_omega, closed) notation = (Omitted, Outfix)
let ascvar : (closed, No.plus_omega, closed) notation = (AscVar, Outfix)

(* Require the argument to be either a valid local variable name (to be bound, so faces of cubical variables are not allowed) or an underscore, and return a corresponding 'string option'. *)
let get_var : type lt ls rt rs. (lt, ls, rt, rs) parse located -> string option =
 fun { value; loc } ->
  with_loc loc @@ fun () ->
  match value with
  | Ident ([ x ], _) when Lexer.valid_var x -> Some x
  | Ident (xs, _) -> fatal (Invalid_variable xs)
  | Placeholder _ -> None
  | _ -> fatal (Parse_error "invalid variable")

(* Process a bare identifier, resolving it into either a variable, a cube variable with face, a constant, a numeral, or a degeneracy name (the latter being an error since it isn't applied to anything). *)
let process_ident ctx loc parts =
  let open Monad.Ops (Monad.Maybe) in
  (* A numeral is an ident whose pieces are composed entirely of digits.  Of course if there are more than two parts it's not a *valid* numeral, but we don't allow it as another kind of token either. *)
  if List.is_empty parts then fatal (Anomaly "empty ident")
  else if Lexer.is_numeral parts then
    try { value = Numeral (Q.of_string (String.concat "." parts)); loc }
    with Invalid_argument _ -> fatal (Invalid_numeral (String.concat "." parts))
  else
    match
      match parts with
      (* The prefix "_root_" skips past the local variables, so that an identifier can refer to a constant that a local variable shadows.  It can't be the name of anything itself, since atomic identifiers can't begin with an underscore. *)
      | "_root_" :: _ :: _ -> None
      | [ x ] ->
          let* _, n = Bwv.find_opt (fun y -> y = Some x) ctx in
          return (Synth (Var (n, None)))
      | [ x; face ] ->
          let* _, v = Bwv.find_opt (fun y -> y = Some x) ctx in
          (* The face is interpreted when we know the dimension of the variable. *)
          if is_face_string face then return (Synth (Var (v, Some face))) else None
      | _ -> None
    with
    | Some tm -> { value = tm; loc }
    | None -> (
        let scope_parts =
          match parts with
          | "_root_" :: (_ :: _ as parts) -> parts
          | _ -> parts in
        match Scope.lookup scope_parts with
        | Some c -> { value = Synth (Const c); loc }
        | None -> (
            match parts with
            | [ str ] when Option.is_some (deg_of_name str) ->
                fatal (Missing_argument_of_degeneracy (`None, str))
            | _ -> fatal (Unbound_variable (String.concat "." parts, []))))

(* If an identifier doesn't resolve, we check whether the user might have meant to project one or more fields from a shorter identifier, and give them a hint that field projections require spaces. *)
let rec detect_spaceless_fields ctx loc (bwd_parts : string Bwd.t) fields found =
  match bwd_parts with
  | Emp | Snoc (Emp, _) -> found
  | Snoc (bwd_parts, fld) ->
      Reporter.discard_errors
        (fun () ->
          let parts = Bwd.to_list bwd_parts in
          ignore (process_ident ctx loc parts);
          detect_spaceless_fields ctx loc bwd_parts (fld :: fields) ((parts, fld :: fields) :: found))
        ~fallback:(fun () -> detect_spaceless_fields ctx loc bwd_parts (fld :: fields) found)

(* Now the master postprocessing function.  Note that this function calls the "process" functions registered for individual notations, but those functions will be defined to call *this* function on their constituents, so we have some "open recursion" going on. *)

let rec process : type n lt ls rt rs.
    (string option, n) Bwv.t -> (lt, ls, rt, rs) parse located -> n check located =
 fun ctx res ->
  let loc = res.loc in
  with_loc loc @@ fun () ->
  match res.value with
  | Notn (n, d) -> (find n).processor ctx (args d) loc
  (* "Application" nodes in result trees are used for anything that syntactically *looks* like an application.  In addition to actual applications of functions, this includes applications of constructors and degeneracy operators, and also field projections.  *)
  | App { fn; arg; _ } -> process_spine ctx fn [ (Wrap arg, res.loc) ]
  | Placeholder _ -> fatal (Unimplemented "unification arguments")
  | Ident (parts, _) ->
      Reporter.try_with
        (fun () -> process_ident ctx loc parts)
        ~fatal:(fun d ->
          (* Rather than failing on an invalid identifier, we report the error as mortal and replace the identifier by a term that fails silently if the typechecker reaches it, so that it can go on to report errors in other parts of the term that don't depend on it.  We report the error now rather than when the typechecker reaches it, since it might never do so if some other part of the term fails. *)
          let failed = { value = Synth (Fail (Dependent "invalid identifier")); loc } in
          match d.message with
          | Unbound_variable (p, _) ->
              let alt = detect_spaceless_fields ctx loc (Bwd.of_list parts) [] [] in
              Reporter.mortal ?loc:d.explanation.loc (Unbound_variable (p, alt));
              failed
          | Missing_argument_of_degeneracy _ | Invalid_numeral _ ->
              Reporter.mortal_diagnostic d;
              failed
          | _ -> fatal_diagnostic d)
  | Constr (ident, _) -> { value = Raw.Constr ({ value = Constr.intern ident; loc }, []); loc }
  | Field _ ->
      (* This can happen if the user tries to project a field from a constructor. *)
      fatal (Parse_error "invalid location for field projection")
  | Key _ ->
      (* A key operation can only be applied postfix to a synthesizing term, never appear in head position. *)
      fatal (Parse_error "invalid location for key operation")
  | Superscript (Some x, str, _) -> (
      match deg_spec_of_string str.value with
      | Some s ->
          let body =
            match x.value with
            | Placeholder _ -> None
            | _ -> Some (process ctx x) in
          { value = Synth (Act (str, s, body)); loc }
      | None -> fatal ?loc:str.loc (Invalid_degeneracy str.value))
  | Superscript (None, _, _) -> fatal (Anomaly "degeneracy is head")
  | Hole { li; ri; stops; num; _ } ->
      let hloc = loc <|> Anomaly "missing location in Hole" in
      {
        value =
          Hole
            {
              scope = ctx;
              loc = hloc;
              li = Interval li;
              ri = Interval ri;
              stops = Token.Stops stops;
              num;
            };
        loc;
      }

and process_spine : type n lt ls rt rs.
    (string option, n) Bwv.t ->
    (lt, ls, rt, rs) parse located ->
    (wrapped_parse * Asai.Range.t option) list ->
    n check located =
 fun ctx tm args ->
  match tm.value with
  | App { fn; arg; _ } -> process_spine ctx fn ((Wrap arg, tm.loc) :: args)
  | _ -> process_apps ctx tm args

and process_apps : type n lt ls rt rs.
    (string option, n) Bwv.t ->
    (lt, ls, rt, rs) parse located ->
    (wrapped_parse * Asai.Range.t option) list ->
    n check located =
 fun ctx tm args ->
  match (tm.value, args) with
  (* A modal field projection "(x :f| _) .field" has the modal ascription "(x :f| _)" as the head of a field application.  We recognize it here, extracting the term x and the locking modality f, and attach the modality name to the raw field projection.  If a non-placeholder type is supplied, we put it on the term as an ascription. *)
  | Notn ((AscVar, _), n), (Wrap { value = Field (fld, pbij, _); loc = fldloc }, _) :: rest -> (
      let Wrap x, modality, Wrap ty = args_of_ascvar (notation_args n) in
      let x = process ctx x in
      let fn =
        match ty.value with
        | Placeholder _ -> (
            match x.value with
            | Synth sfn -> { value = sfn; loc = x.loc }
            | _ -> fatal (Nonsynthesizing "head of modal field projection"))
        | _ ->
            let ty = process ctx ty in
            { value = Asc (x, ty); loc = tm.loc } in
      try
        let fld =
          match int_of_string_opt fld with
          | Some k -> `Int k
          | None -> `Name (fld, List.map int_of_string pbij) in
        process_apply ctx { value = Synth (Field (fn, fld, Some modality)); loc = fldloc } rest
      with Failure _ -> fatal (Invalid_field (String.concat "." ("" :: fld :: pbij))))
  | _ -> process_apps_head ctx tm args

(* Extract the term and locking-modality name from the observations of a modal ascription "(x :f| _)". *)
and args_of_ascvar :
    ?loc:Asai.Range.t ->
    observation list ->
    wrapped_parse * string located list located * wrapped_parse =
 fun ?loc -> function
  | [ Token (ldelim, _); Term x; Token (Colon, _); Term ty; Token (rdelim, _) ] -> (
      match (ldelim, rdelim) with
      | LParen, RParen -> (Wrap x, locate_opt None [], Wrap ty)
      | _ -> fatal ?loc (Parse_error "invalid braces"))
  | [
      Token (ldelim, _);
      Term x;
      Token (Colon, _);
      Term modality;
      Token (Op "|", _);
      Term ty;
      Token (rdelim, _);
    ] -> (
      match (ldelim, rdelim) with
      | LParen, RParen -> (Wrap x, get_modality fst modality, Wrap ty)
      | _ -> fatal ?loc (Parse_error "invalid braces"))
  | _ -> fatal ?loc (Anomaly "invalid notation arguments for ascvar")

and process_apps_head : type n lt ls rt rs.
    (string option, n) Bwv.t ->
    (lt, ls, rt, rs) parse located ->
    (wrapped_parse * Asai.Range.t option) list ->
    n check located =
 fun ctx tm args ->
  match process_head ctx tm with
  | `Deg (str, s) -> (
      match args with
      (* The type of the argument can be given first, in braces.  This is the same as ascribing the argument to that type: "refl {A} a" means "refl (a : A)".  This isn't allowed for pure symmetries, i.e. "sym", for which the braces fall through to be an error like anywhere else. *)
      | (Wrap { value = Notn ((Braces, _), n); _ }, _) :: rest when not (spec_is_perm s) -> (
          match (notation_args n, rest) with
          | [ Token (LBrace, _); Term ty; Token (RBrace, _) ], (Wrap arg, loc) :: args ->
              let ty = process ctx ty in
              let arg = process ctx arg in
              let arg = { value = Synth (Asc (arg, ty)); loc = arg.loc } in
              process_apply ctx { value = Synth (Act (str, s, Some arg)); loc } args
          | [ Token (LBrace, _); Term _; Token (RBrace, _) ], [] ->
              fatal ?loc:tm.loc (Missing_argument_of_degeneracy (`None, str.value))
          | _ -> fatal (Anomaly "invalid notation arguments for braces"))
      | (Wrap arg, loc) :: args ->
          let arg =
            match arg.value with
            | Placeholder _ -> None
            | _ -> Some (process ctx arg) in
          process_apply ctx { value = Synth (Act (str, s, arg)); loc } args
      | [] -> fatal ?loc:tm.loc (Anomaly "process_apps"))
  | `Constr c ->
      let c = { value = c; loc = tm.loc } in
      let loc = ref None in
      (* A constructor argument in braces is an implicit boundary argument of a higher-dimensional constructor, supplied redundantly as documentation; see Raw.Constr. *)
      let cargs =
        List.map
          (fun (Wrap x, l) ->
            loc := l;
            match x.value with
            | Notn ((Braces, _), n) -> (
                match notation_args n with
                | [ Token (LBrace, _); Term arg; Token (RBrace, _) ] ->
                    (process ctx arg, locate_opt x.loc `Implicit)
                | _ -> fatal (Anomaly "invalid notation arguments for braces"))
            | _ -> (process ctx x, locate_opt x.loc `Explicit))
          args in
      { value = Raw.Constr (c, cargs); loc = !loc }
  | `Fn fn -> process_apply ctx fn args

and process_head : type n lt ls rt rs.
    (string option, n) Bwv.t ->
    (lt, ls, rt, rs) parse located ->
    [ `Deg of string located * deg_spec | `Constr of Constr.t | `Fn of n check located ] =
 fun ctx tm ->
  match tm.value with
  | Constr (ident, _) -> `Constr (Constr.intern ident)
  | Ident ([ str ], _) -> (
      match deg_of_name str with
      | Some s -> `Deg (locate_opt tm.loc str, s)
      | None -> `Fn (process ctx tm))
  | _ -> `Fn (process ctx tm)

and process_apply : type n.
    (string option, n) Bwv.t ->
    n check located ->
    (wrapped_parse * Asai.Range.t option) list ->
    n check located =
 fun ctx fn fnargs ->
  match fnargs with
  | [] -> fn
  | (Wrap { value = Field (fld, pbij, _); _ }, loc) :: args -> (
      try
        let fld =
          match int_of_string_opt fld with
          | Some n -> `Int n
          | None -> `Name (fld, List.map int_of_string pbij) in
        let fn =
          match fn.value with
          | Synth sfn -> { value = sfn; loc = fn.loc }
          | _ -> fatal (Nonsynthesizing "head of field application") in
        process_apply ctx { value = Synth (Field (fn, fld, None)); loc } args
      with Failure _ -> fatal (Invalid_field (String.concat "." ("" :: fld :: pbij))))
  | (Wrap { value = Key (parts, _); _ }, loc) :: args ->
      let fn =
        match fn.value with
        | Synth sfn -> { value = sfn; loc = fn.loc }
        | _ -> fatal (Nonsynthesizing "head of key operation") in
      process_apply ctx { value = Synth (Key (fn, parts)); loc } args
  | (Wrap { value = Notn ((Braces, _), n); loc = braceloc }, loc) :: rest -> (
      match args n with
      | [ Token (LBrace, _); Term arg; Token (RBrace, _) ] ->
          let arg = process ctx arg in
          process_apply ctx
            {
              value =
                Synth (App (fn, locate_opt arg.loc (Some arg.value), locate_opt braceloc `Implicit));
              loc;
            }
            rest
      | _ -> fatal (Anomaly "invalid notation arguments for braces"))
  | (Wrap { value = Notn ((Dot, _), _); loc = dotloc }, loc) :: rest ->
      process_apply ctx
        { value = Synth (App (fn, locate_opt dotloc None, locate_opt None `Explicit)); loc }
        rest
  | (Wrap arg, loc) :: args ->
      let arg = process ctx arg in
      process_apply ctx
        {
          value =
            Synth (App (fn, locate_opt arg.loc (Some arg.value), locate_opt arg.loc `Explicit));
          loc;
        }
        args

and process_synth : type n lt ls rt rs.
    (string option, n) Bwv.t -> (lt, ls, rt, rs) parse located -> string -> n synth located =
 fun ctx x str ->
  match process ctx x with
  | { value = Synth value; loc } -> { value; loc }
  | { loc; _ } -> fatal ?loc (Nonsynthesizing str)

type _ processed_tel =
  | Processed_tel :
      ('n, 'k, 'nk) Raw.tel * (string option, 'nk) Bwv.t * (Whitespace.t list, 'k) Vec.t
      -> 'n processed_tel

let rec process_tel : type n. (string option, n) Bwv.t -> some Parameter.t list -> n processed_tel =
 fun ctx parameters ->
  match parameters with
  | [] -> Processed_tel (Emp, ctx, [])
  | { names = Some names; modality; ty = Some ty; _ } :: parameters ->
      process_vars ctx names (Some (process_modality modality, ty)) parameters

and process_vars : type n.
    (string option, n) Bwv.t ->
    (string option * Whitespace.t list) list ->
    (* We only carry the modality and type if we are at the first variable in the list. *)
    (string located list located * wrapped_parse) option ->
    some Parameter.t list ->
    n processed_tel =
 fun ctx names argty parameters ->
  match names with
  | [] -> process_tel ctx parameters
  | (name, w) :: names -> (
      match argty with
      | Some (modality, Wrap ty) ->
          (* The type is shared by all the variables, so we process it only once, in the scope outside all of them. *)
          let pty = process ctx ty in
          let (Processed_tel (tel, ctx, ws)) =
            process_vars (Bwv.snoc ctx name) names None parameters in
          Processed_tel (Ext (locate_opt None name, modality, pty, tel), ctx, w :: ws)
      | None ->
          (* The remaining variables that share the type of the previous one. *)
          let (Processed_tel (tel, ctx, ws)) =
            process_vars (Bwv.snoc ctx name) names None parameters in
          Processed_tel (Same (locate_opt None name, tel), ctx, w :: ws))

let get_pattern : type lt1 ls1 rt1 rs1. (lt1, ls1, rt1, rs1) parse located -> Matchpattern.t =
 fun pat ->
  let rec go : type n lt1 ls1 rt1 rs1.
      (lt1, ls1, rt1, rs1) parse located -> (Matchpattern.arg, n) Vec.t located -> Matchpattern.t =
   fun pat pats ->
    match pat.value with
    | Ident ([ x ], _) when Lexer.valid_var x -> (
        match pats.value with
        | [] -> Var (locate_opt pat.loc (Some x))
        | _ -> fatal ?loc:pat.loc (Parse_error "invalid pattern identifier"))
    | Ident (xs, _) -> fatal ?loc:pat.loc (Invalid_variable xs)
    | Placeholder _ -> (
        match pats.value with
        | [] -> Var (locate_opt pat.loc None)
        | _ -> fatal ?loc:pat.loc (Parse_error "invalid pattern placeholder"))
    | Constr (c, _) -> Constr (locate_opt pat.loc (Constr.intern c), pats.value)
    | App { fn; arg; _ } -> (
        (* Since we accumulate the arguments from right to left, a boundary pattern is prepended to the boundary of the argument we've already seen. *)
        match arg.value with
        (* An argument of a constructor pattern that's enclosed in braces is an explicit pattern for a face of the boundary of the following higher-dimensional pattern variable. *)
        | Notn ((Braces, _), n) -> (
            match args n with
            | [ Token (LBrace, _); Term bdry; Token (RBrace, _) ] -> (
                match pats.value with
                | [] ->
                    fatal ?loc:arg.loc
                      (Parse_error "boundary pattern must be followed by the pattern it belongs to")
                | { boundary; pat } :: rest ->
                    let boundary = go bdry (locate_opt bdry.loc Vec.[]) :: boundary in
                    go fn
                      (locate_opt pats.loc
                         ({ boundary; pat } :: rest : (Matchpattern.arg, n) Vec.t)))
            | _ -> fatal (Anomaly "invalid notation arguments for braces"))
        | _ ->
            go fn
              (locate_opt pats.loc
                 (Matchpattern.explicit (go arg (locate_opt arg.loc Vec.[])) :: pats.value
                   : (Matchpattern.arg, n Fwn.suc) Vec.t)))
    | Notn (notn, n) -> pattern notn (args n) pat.loc
    | _ -> fatal ?loc:pat.loc (Parse_error "invalid pattern") in
  go pat (locate_opt pat.loc Vec.[])

(* Interpret a term written at a binding position of a user notation: a variable or an underscore, possibly ascribed in parentheses to a type, with or without a modality.  Ascriptions of more than one variable, or in braces, are rejected, since a user notation's binder is a single explicit variable. *)
let get_binder : type lt ls rt rs.
    (lt, ls, rt, rs) parse located ->
    string option * (string Asai.Range.located list Asai.Range.located * wrapped_parse) option =
 fun x ->
  match x.value with
  | Notn ((AscVar, _), n) -> (
      match notation_args n with
      | Token (LBrace, _) :: _ -> fatal ?loc:x.loc (Parse_error "notation binder can't be implicit")
      | obs ->
          let Wrap v, modality, ty = args_of_ascvar ?loc:x.loc obs in
          (get_var v, Some (modality, ty)))
  | _ -> (get_var x, None)

(* Now that we've defined these functions, we can pass them back to User. *)
let () =
  User.global_processor :=
    { process = (fun ctx x -> process ctx x); pattern = get_pattern; binder = get_binder }
