open Bwd
open Util
open Modal
open Dim
open Postprocess
open Print
open PPrint
open Core
open Raw
open Reporter
open Notation
open Monad.Ops (Monad.Maybe)
open Range
open Modalities

let invalid ?loc str = fatal ?loc (Anomaly ("invalid notation arguments for " ^ str))

(* ********************
   Braces
 ******************** *)

(* Braces were defined in Postprocess; here we say how to parse and print them, and how *not* to process them on their own. *)

let () =
  make Postprocess.braces
    {
      name = "braces";
      tree = Closed_entry (eop LBrace (term RBrace (Done_closed Postprocess.braces)));
      processor = (fun _ _ loc -> fatal ?loc (Parse_error "invalid braces"));
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "braces"));
      print_term =
        Some
          (fun obs ->
            match obs with
            | [ Token (LBrace, (wslbrace, _)); Term body; Token (RBrace, (wsrbrace, _)) ] ->
                let ptm, wtm = pp_term body in
                ( Token.pp LBrace
                  ^^ pp_ws `None wslbrace
                  ^^ ptm
                  ^^ pp_ws `None wtm
                  ^^ Token.pp RBrace,
                  wsrbrace )
            | _ -> invalid "braces");
      print_case = None;
      is_case = (fun _ -> false);
    }

(* ********************
   The universe
 ******************** *)

(* There is a universe notation for each mode, named after it.  Since different sources can give a mode different names, a notation is identified by the mode together with the name. *)
type (_, _, _) identity += UU : 'mode Mode.t * string -> (closed, No.plus_omega, closed) identity

(* ********************
   Ascription
 ******************** *)

type (_, _, _) identity += Asc : (No.strict opn, No.minus_omega, No.nonstrict opn) identity

let asc : (No.strict opn, No.minus_omega, No.nonstrict opn) notation = (Asc, Infixr No.minus_omega)

let () =
  make asc
    {
      name = "ascription";
      tree = Open_entry (eop Colon (done_open asc));
      processor =
        (fun ctx obs loc ->
          match obs with
          | [ Term tm; Token (Colon, _); Term ty ] ->
              let tm = process ctx tm in
              let ty = process ctx ty in
              { value = Synth (Asc (tm, ty)); loc }
          | _ -> invalid ?loc "ascription");
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "ascription"));
      (* Ascriptions are never part of case trees. *)
      print_term =
        Some
          (fun obs ->
            match obs with
            | [ Term tm; Token (Colon, (wscolon, _)); Term ty ] ->
                let ptm, wtm = pp_term tm in
                let pty, wty = pp_term ty in
                ( align
                    (group
                       (ptm ^^ pp_ws `Break wtm ^^ Token.pp Colon ^^ pp_ws `Nobreak wscolon ^^ pty)),
                  wty )
            | _ -> invalid "ascription");
      print_case = None;
      is_case = (fun _ -> false);
    }

(* ********************
   Ascribed variables
 ******************** *)

(* We implement a special notation for ascribed variable lists in parentheses, such as "(x y : A)".  On its own, this is processed the same as an ascription inside parentheses, but as a component of other notations like abstractions and pi-types it is looked for specially.  We do it this way so that modal ascriptions "(x y : □ | A)" can also be included in ascribed variables but not in ordinary ascriptions.  Also allows { braces } for implicit arguments. *)

(* AscVar's identity and notation are declared in Postprocess (so that modal projections can be recognized there); here we define its parsing and printing. *)

let ascvar_body rdelim =
  term Colon (terms [ (rdelim, Done_closed ascvar); (Op "|", term rdelim (Done_closed ascvar)) ])

let () =
  make ascvar
    {
      name = "parenthesized ascription";
      tree = Closed_entry (eops [ (LParen, ascvar_body RParen); (LBrace, ascvar_body RBrace) ]);
      processor =
        (fun ctx obs loc ->
          match obs with
          | [ Token (LParen, _); Term tm; Token (Colon, _); Term ty; Token (RParen, _) ] ->
              let tm = process ctx tm in
              let ty = process ctx ty in
              { value = Synth (Asc (tm, ty)); loc }
          | [
           Token (LParen, _);
           Term _;
           Token (Colon, _);
           Term _;
           Token (Op "|", (_, loc));
           Term _;
           Token (RParen, _);
          ] -> fatal ?loc (Parse_error "bare modal ascriptions not allowed")
          | Token (LBrace, (_, loc)) :: _ -> fatal ?loc (Parse_error "bare braces")
          | _ -> invalid ?loc "parenthesized ascription");
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "parenthesized ascription"));
      print_term =
        Some
          (fun obs ->
            match obs with
            | [
             Token (ldelim, (wslparen, _));
             Term tm;
             Token (Colon, (wscolon, _));
             Term ty;
             Token (rdelim, (wsrparen, _));
            ] ->
                let ptm, wtm = pp_term tm in
                let pty, wty = pp_term ty in
                ( group
                    (Token.pp ldelim
                    ^^ align
                         (pp_ws `None wslparen
                         ^^ align
                              (group
                                 (ptm
                                 ^^ pp_ws `Break wtm
                                 ^^ Token.pp Colon
                                 ^^ pp_ws `Nobreak wscolon
                                 ^^ pty))
                         ^^ pp_ws `None wty
                         ^^ Token.pp rdelim)),
                  wsrparen )
            | [
             Token (ldelim, (wslparen, _));
             Term tm;
             Token (Colon, (wscolon, _));
             Term modality;
             Token (Op "|", (wsbar, _));
             Term ty;
             Token (rdelim, (wsrparen, _));
            ] ->
                let ptm, wtm = pp_term tm in
                let pty, wty = pp_term ty in
                let m = (get_modality Fun.id modality).value in
                ( group
                    (Token.pp ldelim
                    ^^ align
                         (pp_ws `None wslparen
                         ^^ align
                              (group
                                 (ptm
                                 ^^ pp_ws `Break wtm
                                 ^^ Token.pp Colon
                                 ^^ pp_modality wscolon m wsbar
                                 ^^ pty))
                         ^^ pp_ws `None wty
                         ^^ Token.pp rdelim)),
                  wsrparen )
            | _ -> invalid "parenthesized ascription");
      print_case = None;
      is_case = (fun _ -> false);
    }

(* ********************
   Abstraction
 ******************** *)

(* Abstractions (and cube abstractions) are encoded as a right-associative infix operator that inspects its left-hand argument deeply before processing it, expecting it to look like an application spine of variables, and then instead binds those variables in its right-hand argument. *)

type (_, _, _) identity +=
  | Abs : (No.strict opn, No.minus_omega_plus_one, No.nonstrict opn) identity
  | Cubeabs : (No.strict opn, No.minus_omega_plus_one, No.nonstrict opn) identity

let abs : (No.strict opn, No.minus_omega_plus_one, No.nonstrict opn) notation =
  (Abs, Infixr No.minus_omega_plus_one)

let cubeabs : (No.strict opn, No.minus_omega_plus_one, No.nonstrict opn) notation =
  (Cubeabs, Infixr No.minus_omega_plus_one)

type _ extended_ctx =
  | Extctx :
      ('n, 'm, 'nm) N.plus
      * (Asai.Range.t option * wrapped_parse option * [ `Implicit | `Explicit ], 'm) Bwv.t
      * (string option, 'nm) Bwv.t
      * (string located list located, 'm) Bwv.t
      -> 'n extended_ctx

(* Like get_var, but could be a sequence of variables like "x y z", returned as a Bwd. *)
let rec get_var_list : type lt ls rt rs. (lt, ls, rt, rs) parse located -> string option Bwd.t =
 fun { value; loc } ->
  with_loc loc @@ fun () ->
  match value with
  | App { fn; arg; _ } -> Snoc (get_var_list fn, get_var arg)
  | Ident ([ x ], _) when Lexer.valid_var x -> Snoc (Emp, Some x)
  | Ident (xs, _) -> fatal (Invalid_variable xs)
  | Placeholder _ -> Snoc (Emp, None)
  | _ -> fatal (Parse_error "invalid variable list")

(* Get one variable bare, one variable in braces, or one or more variables enclosed in parentheses or braces and ascribed. *)
let get_var_asc_implicit : type lt ls rt rs.
    (lt, ls, rt, rs) parse located ->
    (string option list * string located list located * wrapped_parse option)
    * [ `Implicit | `Explicit ] =
 fun v ->
  match v.value with
  | Notn ((AscVar, _), n) -> (
      match args n with
      | [ Token (ldelim, _); Term x; Token (Colon, _); Term ty; Token (rdelim, _) ] ->
          let implicit =
            match (ldelim, rdelim) with
            | LParen, RParen -> `Explicit
            | LBrace, RBrace -> `Implicit
            | _ -> invalid "delimiters" in
          ((Bwd.to_list (get_var_list x), locate_opt None [], Some (Wrap ty)), implicit)
      | [
       Token (ldelim, _);
       Term x;
       Token (Colon, _);
       Term modality;
       Token (Op "|", _);
       Term ty;
       Token (rdelim, _);
      ] ->
          let implicit =
            match (ldelim, rdelim) with
            | LParen, RParen -> `Explicit
            | LBrace, RBrace -> `Implicit
            | _ -> invalid "delimiters" in
          let modality = get_modality fst modality in
          ((Bwd.to_list (get_var_list x), modality, Some (Wrap ty)), implicit)
      | _ -> invalid "ascvar")
  | Notn ((Braces, _), n) -> (
      match args n with
      | [ Token (LBrace, _); Term v; Token (RBrace, _) ] ->
          (([ get_var v ], locate_opt None [], None), `Implicit)
      | _ -> fatal ?loc:v.loc (Parse_error "invalid implicit variable"))
  | _ -> (([ get_var v ], locate_opt None [], None), `Explicit)

(* Get a sequence of variables, as in the domain of an abstraction, some possibly enclosed in braces to mean they are implicit. *)
let rec get_vars : type n lt ls rt rs.
    (string option, n) Bwv.t -> (lt, ls, rt, rs) parse located -> n extended_ctx =
 fun ctx vars ->
  let rec go :
      n extended_ctx ->
      Asai.Range.t option ->
      string option list ->
      string located list located ->
      wrapped_parse option ->
      [ `Implicit | `Explicit ] ->
      n extended_ctx =
   fun extctx loc xs modality dom implicit ->
    match (extctx, xs) with
    | Extctx (ab, locs, ctx, modalities), x :: xs ->
        go
          (Extctx
             ( Suc ab,
               Snoc (locs, (loc, dom, implicit)),
               Bwv.snoc ctx x,
               Bwv.snoc modalities modality ))
          loc xs modality dom implicit
    | _, [] -> extctx in
  match vars.value with
  | App { fn; arg; _ } ->
      let (xs, modality, dom), implicit = get_var_asc_implicit arg in
      go (get_vars ctx fn) arg.loc xs modality dom implicit
  | _ ->
      let (xs, modality, dom), implicit = get_var_asc_implicit vars in
      go (Extctx (Zero, Emp, ctx, Emp)) vars.loc xs modality dom implicit

let rec raw_lam : type a b ab.
    (string option, ab) Bwv.t ->
    [ `Cube of (D.wrapped * Asai.Range.t option) option ref | `Normal ] located ->
    (a, b, ab) N.plus ->
    (string located list located, b) Bwv.t ->
    (Asai.Range.t option * wrapped_parse option * [ `Explicit | `Implicit ], b) Bwv.t ->
    ab check located ->
    a check located =
 fun ctx cube ab modalities locs body ->
  match (ab, modalities, locs) with
  | Zero, Emp, Emp -> body
  | Suc ab, Snoc (modalities, modality), Snoc (locs, (loc, dom, implicit)) ->
      let (Snoc (ctx, x)) = ctx in
      let name = locate_opt loc x in
      let value =
        match (dom, body) with
        | None, _ -> Lam { name; cube; implicit; dom = None; body }
        | Some (Wrap dom), { value = Synth body; loc } ->
            Synth (AscLam (name, modality, process ctx dom, locate_opt loc body))
        | Some (Wrap dom), _ ->
            let dom = Some (modality, Some (process ctx dom)) in
            Lam { name; cube; implicit; dom; body } in
      raw_lam ctx cube ab modalities locs { value; loc = Range.merge_opt loc body.loc }

let process_abs cube ctx obs _loc =
  (* The loc argument isn't used here since we can deduce the locations of each lambda by merging its variables with its body. *)
  match obs with
  | [ Term vars; Token (tok, (_, mloc)); Term body ]
    when (tok = DblMapsto && cube = `Cube) || (tok = Mapsto && cube = `Normal) ->
      let (Extctx (ab, data, ctx, modalities)) = get_vars ctx vars in
      let cube =
        match cube with
        | `Normal -> locate `Normal mloc
        | `Cube -> locate (`Cube (ref None)) mloc in
      raw_lam ctx cube ab modalities data (process ctx body)
  | _ -> invalid "abstraction"

(* Abstractions are printed bundled with let-bindings. *)

(* ********************
   Telescopes
   ******************** *)

(* These functions inspect and process multiple-variable type declarations like "x y z : A", such as appear (in paretheses) in the domain of a Π-type. *)

(* Inspect 'xs', expecting it to be a spine of valid bindable local variables or underscores, and produce a list of those variables with their locations, consing it onto the accumulator argument 'vars'. *)
let rec process_var_list : type lt ls rt rs.
    (lt, ls, rt, rs) parse located ->
    (string option located * Whitespace.t list) list ->
    (string option located * Whitespace.t list) list option =
 fun { value; loc } vars ->
  match value with
  | Ident ([ x ], w) when Lexer.valid_var x -> Some ((locate_opt loc (Some x), w) :: vars)
  | Placeholder w -> Some ((locate_opt loc None, w) :: vars)
  | App { fn; arg = { value = Ident ([ x ], w); loc }; _ } when Lexer.valid_var x ->
      process_var_list fn ((locate_opt loc (Some x), w) :: vars)
  | App { fn; arg = { value = Placeholder w; loc }; _ } ->
      process_var_list fn ((locate_opt loc None, w) :: vars)
  (* There's a choice here: an invalid variable name could still be a valid term, so we could allow for instance (x.y : A) → B to be parsed as a non-dependent function type.  But that seems a recipe for confusion. *)
  | Ident (name, _) -> fatal ?loc (Invalid_variable name)
  | App { arg = { value = Ident (xs, _); loc }; _ } -> fatal ?loc (Invalid_variable xs)
  | _ -> None

(* The names of a list of variables produced by process_var_list. *)
let var_names : (string option located * Whitespace.t list) list -> string option list =
 fun vars -> List.map (fun ((x : string option located), _) -> x.value) vars

(* The variables bound by a group of domains of a pi-type that share a type, such as "(x y : A)", as a nonempty Namevec, together with the scope extended by them. *)
type _ pi_vars =
  | Pi_vars : ('n, 'b Fwn.suc, 'nb) Indexed.Namevec.t * (string option, 'nb) Bwv.t -> 'n pi_vars

let rec pi_vars : type n.
    (string option, n) Bwv.t ->
    string option located ->
    (string option located * Whitespace.t list) list ->
    n pi_vars =
 fun ctx x xs ->
  let ctx = Bwv.snoc ctx x.value in
  match xs with
  | [] -> Pi_vars ([ x ], ctx)
  | (y, _) :: ys ->
      let (Pi_vars (names, ctx)) = pi_vars ctx y ys in
      Pi_vars (x :: names, ctx)

(* A group of typed parameters that share a type, such as "(x y : A)" or "(x y :♭| A)". *)
type param_group = {
  vars : (string option located * Whitespace.t list) list;
  modality : string located list located;
  ty : wrapped_parse;
}

(* Split an application spine such as "f (x y : A) (z :♭| B)" into its head and the groups of typed parameters that the head is applied to, consing the latter onto the accumulator argument 'params'.  The head is whatever remains when there are no more typed parameters at the end of the spine, so the caller must check that it has the expected form.  The string describes the parameters, for error messages. *)
let rec split_params : type lt ls rt rs.
    string -> (lt, ls, rt, rs) parse located -> param_group list -> wrapped_parse * param_group list
    =
 fun str tm params ->
  match tm.value with
  | App { fn; arg = { value = Notn ((AscVar, _), n); loc }; _ } -> (
      let group xs modality ty =
        match process_var_list xs [] with
        | Some vars -> split_params str fn ({ vars; modality; ty } :: params)
        | None -> fatal ?loc (Parse_error ("invalid " ^ str ^ " variables")) in
      match args n with
      | [ Token (LParen, _); Term xs; Token (Colon, _); Term ty; Token (RParen, _) ] ->
          group xs (locate_opt None []) (Wrap ty)
      | [
       Token (LParen, _);
       Term xs;
       Token (Colon, _);
       Term modality;
       Token (Op "|", _);
       Term ty;
       Token (RParen, _);
      ] -> group xs (get_modality fst modality) (Wrap ty)
      | _ -> fatal ?loc (Parse_error ("invalid " ^ str)))
  | _ -> (Wrap tm, params)

(* ********************
   Let-binding
 ******************** *)

(* Coloneq is an auxiliary notation only used as a sub-notation of others, such as tuples (see below).  We declare it here since let-bindings of tuple patterns also inspect it. *)
type (_, _, _) identity += Coloneq : (No.strict opn, No.minus_omega, No.nonstrict opn) identity

let coloneq : (No.strict opn, No.minus_omega, No.nonstrict opn) notation =
  (Coloneq, Infixr No.minus_omega)

(* Let-in doesn't need to be right-associative in order to chain, because it is left-closed, but we make it right-associative anyway for consistency.  *)

type (_, _, _) identity +=
  | Let : (closed, No.minus_omega_plus_one, No.nonstrict opn) identity
  | Letrec : (closed, No.minus_omega_plus_one, No.nonstrict opn) identity
  | Letonly : (closed, No.minus_omega_plus_one, No.nonstrict opn) identity

let letin : (closed, No.minus_omega_plus_one, No.nonstrict opn) notation =
  (Let, Prefixr No.minus_omega_plus_one)

(* The keyword "let" that begins a let-binding, let-rec, or let-only can be superscripted by a dimension, although only a let-only allows a nontrivial one.  This splits it off an observation list, returning its whitespace, its superscript if any, and the rest of the observations. *)
let split_let (obs : observation list) :
    (Whitespace.t list * (string located * Whitespace.t list) option * observation list) option =
  match obs with
  | Token (Let, (ws, _)) :: obs | Ss_token ((Let, (ws, _)), []) :: obs -> Some (ws, None, obs)
  | Ss_token ((Let, (ws, _)), [ sup ]) :: obs -> Some (ws, Some sup, obs)
  | _ -> None

(* Split off the "let" of an ordinary let-binding or let-rec, which can't have a superscript. *)
let split_let_nodim (obs : observation list) : observation list option =
  match split_let obs with
  | Some (_, None, obs) -> Some obs
  | Some (_, Some _, _) -> fatal (Parse_error "only a let-only can have a dimension")
  | None -> None

(* A tuple pattern, such as "(x, y)" or "(fst ≔ x, snd ≔ (y, _))", can be let-bound.  Like a tuple, it can have labeled and unlabeled components, and like a tuple it is distinguished from ordinary parentheses by containing a comma or a labeled component.  Each component is a variable, a blank "_" that binds nothing, a dot "." for a modally filtered field, or a nested tuple pattern, possibly in (redundant) ordinary parentheses.  We process it along with the scope extended by its variables. *)
type _ processed_tuple_pattern =
  | Processed_tuple_pattern :
      ('n, 'c) Raw.tuple_pattern * (string option, 'c) Bwv.t
      -> 'n processed_tuple_pattern

type _ processed_let_pattern =
  | Processed_let_pattern :
      ('n, 'c) Raw.let_pattern * (string option, 'c) Bwv.t
      -> 'n processed_let_pattern

(* If a term is a tuple (rather than ordinary parentheses), return the observations of its components (with their separating commas and the closing parenthesis). *)
let tuple_components : type lt ls rt rs. (lt, ls, rt, rs) parse located -> observation list option =
 fun tm ->
  match tm.value with
  | Notn ((Parens, _), n) -> (
      match args n with
      | Token (LParen, _) :: (Term { value = Notn ((Coloneq, _), _); _ } :: _ as obs) -> Some obs
      | [ Token (LParen, _); Term _; Token (RParen, _) ] -> None
      | Token (LParen, _) :: obs -> Some obs
      | _ -> None)
  | _ -> None

let rec process_tuple_pattern : type n.
    (string option, n) Bwv.t -> observation list -> n processed_tuple_pattern =
 fun ctx obs ->
  let component : type lt ls rt rs.
      string option located -> (lt, ls, rt, rs) parse located -> observation list -> _ =
   fun lbl pat obs ->
    match pat.value with
    | Notn ((Dot, _), _) ->
        let (Processed_tuple_pattern (rest, ctx)) = process_tuple_pattern ctx obs in
        Processed_tuple_pattern (Tuple_dot (lbl, pat.loc, rest), ctx)
    | _ ->
        let (Processed_let_pattern (comp, ctx)) = process_let_pattern ctx pat in
        let (Processed_tuple_pattern (rest, ctx)) = process_tuple_pattern ctx obs in
        Processed_tuple_pattern (Tuple_component (lbl, comp, rest), ctx) in
  match obs with
  | [ Token (RParen, _) ] -> Processed_tuple_pattern (Tuple_end, ctx)
  | Token (Op ",", _) :: obs -> process_tuple_pattern ctx obs
  | Term { value = Notn ((Coloneq, _), n); _ } :: obs -> (
      match args n with
      | [ Term { value = Ident ([ fld ], _); loc = xloc }; Token (Coloneq, _); Term pat ]
        when Lexer.valid_field fld ->
          (* Duplicate labels are reported when typechecking, so that other errors can be reported too. *)
          component (locate_opt xloc (Some fld)) pat obs
      | [ Term { value = Placeholder _; loc = xloc }; Token (Coloneq, _); Term pat ] ->
          component (locate_opt xloc None) pat obs
      | [ Term x; Token (Coloneq, _); _ ] -> fatal ?loc:x.loc Invalid_field_in_tuple
      | _ -> invalid "tuple pattern")
  | Term pat :: obs -> component (locate_opt None None) pat obs
  | _ -> invalid "tuple pattern"

and process_let_pattern : type n lt ls rt rs.
    (string option, n) Bwv.t -> (lt, ls, rt, rs) parse located -> n processed_let_pattern =
 fun ctx pat ->
  match (pat.value, tuple_components pat) with
  | Placeholder _, _ -> Processed_let_pattern (Let_blank pat.loc, ctx)
  | Ident _, _ ->
      let x = get_var pat in
      Processed_let_pattern (Let_var (locate_opt pat.loc x), Bwv.snoc ctx x)
  | _, Some obs ->
      let (Processed_tuple_pattern (nested, ctx)) = process_tuple_pattern ctx obs in
      Processed_let_pattern (Let_tuple (locate_opt pat.loc nested), ctx)
  | Notn ((Parens, _), n), None -> (
      match args n with
      | [ Token (LParen, _); Term inner; Token (RParen, _) ] -> process_let_pattern ctx inner
      | _ -> invalid "tuple pattern")
  | _ -> fatal ?loc:pat.loc (Parse_error "invalid tuple pattern")

(* The variable bound by a let-binding or let-rec can be followed by typed parameters, as in "let f (x : A) : B ≔ M in N".  This is shorthand for giving it a function type and value, "let f : (x : A) → B ≔ x ↦ M in N".  We split off the parameters, checking that if there are any then what's left is a variable, since a tuple pattern can't have parameters. *)
let split_let_params : type lt ls rt rs.
    (lt, ls, rt, rs) parse located -> wrapped_parse * param_group list =
 fun x ->
  match split_params "let-binding parameter" x [] with
  | _, [] -> (Wrap x, [])
  | Wrap f, params ->
      let _ = get_var f in
      (Wrap f, params)

(* Process the type of a let-bound variable with parameters, as an iterated pi-type. *)
let rec process_params_pi : type n.
    (string option, n) Bwv.t -> param_group list -> wrapped_parse -> n check located =
 fun ctx params (Wrap cod) ->
  match params with
  | [] -> process ctx cod
  | { vars = []; _ } :: params -> process_params_pi ctx params (Wrap cod)
  | { vars = (x, _) :: xs; modality; ty = Wrap dom } :: params ->
      let dom = process ctx dom in
      let (Pi_vars (names, ctx)) = pi_vars ctx x xs in
      let cod = process_params_pi ctx params (Wrap cod) in
      { value = Synth (Pi (names, modality, dom, cod)); loc = Range.merge_opt x.loc cod.loc }

(* Process the value of a let-bound variable with parameters, as an iterated abstraction.  If the variable has no type, then the abstractions are ascribed with the types of the parameters, so that they can synthesize; otherwise those types are already in the pi-type, so we don't process them again. *)
let process_params_lam : type n.
    (string option, n) Bwv.t ->
    [ `Ascribed | `Unascribed ] ->
    param_group list ->
    wrapped_parse ->
    n check located =
 fun ctx ascribed params (Wrap body) ->
  let (Extctx (ab, data, ctx, modalities)) =
    List.fold_left
      (fun extctx { vars; modality; ty } ->
        let dom =
          match ascribed with
          | `Ascribed -> Some ty
          | `Unascribed -> None in
        List.fold_left
          (fun (Extctx (ab, data, ctx, modalities)) ((x : string option located), _) ->
            Extctx
              ( Suc ab,
                Snoc (data, (x.loc, dom, `Explicit)),
                Bwv.snoc ctx x.value,
                Bwv.snoc modalities modality ))
          extctx vars)
      (Extctx (Zero, Emp, ctx, Emp))
      params in
  raw_lam ctx (locate_opt None `Normal) ab modalities data (process ctx body)

(* Process the value of a let-binding with parameters, and optionally a type.  As without parameters, the type can also be a placeholder, meaning the same as omitting it. *)
let process_let_params_value : type n.
    (string option, n) Bwv.t ->
    param_group list ->
    wrapped_parse option ->
    wrapped_parse ->
    n synth located =
 fun ctx params ty tm ->
  match ty with
  | None | Some (Wrap { value = Placeholder _; _ }) -> (
      match process_params_lam ctx `Ascribed params tm with
      | { value = Synth value; loc } -> { value; loc }
      | _ ->
          (* The parameters all have types, so if the abstraction doesn't synthesize then it's because its body doesn't. *)
          let (Wrap body) = tm in
          fatal ?loc:body.loc (Nonsynthesizing "value of let"))
  | Some ty ->
      let ty = process_params_pi ctx params ty in
      let tm = process_params_lam ctx `Unascribed params tm in
      { value = Asc (tm, ty); loc = Range.merge_opt ty.loc tm.loc }

(* The value of a let-binding with a type, and perhaps with parameters, which becomes an ascription.  The type can also be a placeholder, meaning that the value must synthesize; this is the same as omitting the type in a non-modal let-binding, but a modal one has to have a type in order to write the modality. *)
let process_let_value : type n.
    (string option, n) Bwv.t -> param_group list -> observation -> observation -> n synth located =
 fun ctx params ty tm ->
  match (params, ty, tm) with
  | [], Term { value = Placeholder _; _ }, Term tm -> process_synth ctx tm "value of let"
  | [], Term ty, Term tm ->
      let ty = process ctx ty in
      let tm = process ctx tm in
      { value = Asc (tm, ty); loc = Range.merge_opt ty.loc tm.loc }
  | _ :: _, Term ty, Term tm -> process_let_params_value ctx params (Some (Wrap ty)) (Wrap tm)
  | _ -> invalid "let"

(* Process the variable or tuple pattern, bound value, and body of a let-binding.  We process the variable or pattern first, so that errors in it are reported before those in the value. *)
let process_let_binding : type n lt ls rt rs.
    (string option, n) Bwv.t ->
    (lt, ls, rt, rs) parse located ->
    string located list located ->
    (unit -> n synth located) ->
    observation ->
    Asai.Range.t option ->
    n check located =
 fun ctx x modality v body loc ->
  match (tuple_components x, body) with
  | Some obs, Term body ->
      let (Processed_tuple_pattern (pat, bodyctx)) = process_tuple_pattern ctx obs in
      let v = v () in
      let body = process bodyctx body in
      let pattern = locate_opt x.loc (Let_tuple (locate_opt x.loc pat)) in
      { value = Synth (Let { modality; tm = v; pattern; body }); loc }
  | None, Term body ->
      let name = get_var x in
      let v = v () in
      let body = process (Bwv.snoc ctx name) body in
      let pattern = locate_opt x.loc (Let_var (locate_opt x.loc name)) in
      { value = Synth (Let { modality; tm = v; pattern; body }); loc }
  | _ -> invalid "let"

let process_let : type n.
    (string option, n) Bwv.t -> observation list -> Asai.Range.t option -> n check located =
 fun ctx obs loc ->
  match split_let_nodim obs with
  | Some
      [
        Term x;
        Token (Colon, _);
        (Term _ as ty);
        Token (Coloneq, _);
        (Term _ as tm);
        Token (In, _);
        body;
      ] ->
      let Wrap x, params = split_let_params x in
      process_let_binding ctx x (locate_opt None [])
        (fun () -> process_let_value ctx params ty tm)
        body loc
  | Some [ Term x; Token (Coloneq, _); Term tm; Token (In, _); body ] ->
      let Wrap x, params = split_let_params x in
      process_let_binding ctx x (locate_opt None [])
        (fun () ->
          match params with
          | [] -> process_synth ctx tm "value of let"
          | _ :: _ -> process_let_params_value ctx params None (Wrap tm))
        body loc
  | Some
      [
        Term x;
        Token (Colon, _);
        Term modality;
        Token (Op "|", _);
        (Term _ as ty);
        Token (Coloneq, _);
        (Term _ as tm);
        Token (In, _);
        body;
      ] ->
      let modality = get_modality fst modality in
      (* With parameters, it would be unclear that the modality annotates the variable being bound rather than the output type, so we don't allow that.  But that's the only thing it could mean, so we report the error as mortal and go on with that meaning, to find any other errors. *)
      let Wrap x, params = split_let_params x in
      if not (List.is_empty params) then mortal ?loc:modality.loc Modal_let_with_parameters;
      process_let_binding ctx x modality (fun () -> process_let_value ctx params ty tm) body loc
  | _ -> invalid "let"

let letin_tree =
  Closed_entry
    (eop_ss Let
       (terms
          [
            (Coloneq, term In (Done_closed letin));
            ( Colon,
              terms
                [
                  (Coloneq, term In (Done_closed letin));
                  (Op "|", term Coloneq (term In (Done_closed letin)));
                ] );
          ]))

(* ********************
   Let rec
 ******************** *)

let letrec : (closed, No.minus_omega_plus_one, No.nonstrict opn) notation =
  (Letrec, Prefixr No.minus_omega_plus_one)

type (_, _) letrec_terms =
  | Letrec_terms :
      ('a, 'b, 'ab) tel
      * ('c, 'b, 'cb) Fwn.fplus
      * ('ab check located, 'cb) Vec.t
      * 'ab check located
      -> ('c, 'a) letrec_terms

(* We pre-process the observation list by replacing the initial "let rec" by another "and", so that this recursive function can treat all cases equally.  The bound terms can only be processed once all the variables are in scope, so until then we save them along with their parameters. *)
let rec process_letrec_terms : type c a.
    (string option, a) Bwv.t ->
    observation list ->
    (param_group list * wrapped_parse, c) Bwv.t ->
    c N.t ->
    (c, a) letrec_terms =
 fun ctx obs terms c ->
  match obs with
  | Token (And, _) :: Term x :: Token (Colon, _) :: Term ty :: Token (Coloneq, _) :: Term tm :: rest
    ->
      let Wrap x, params = split_let_params x in
      let x = locate_opt x.loc (get_var x) in
      let ty = process_params_pi ctx params (Wrap ty) in
      let (Letrec_terms (tel, Suc cb, terms, body)) =
        process_letrec_terms (Snoc (ctx, x.value)) rest (Snoc (terms, (params, Wrap tm))) (N.suc c)
      in
      Letrec_terms (Ext (x, locate_opt None [], ty, tel), cb, terms, body)
  | [ Token (In, _); Term body ] ->
      let (Fplus cb) = Fwn.fplus c in
      let body = process ctx body in
      let terms =
        Bwv.mmap (fun [ (params, tm) ] -> process_params_lam ctx `Unascribed params tm) [ terms ]
      in
      Letrec_terms (Emp, cb, Bwv.prepend cb terms [], body)
  | _ -> invalid "let-rec"

let process_letrec ctx obs loc =
  match split_let_nodim obs with
  | Some (Token (Rec, _) :: obs) ->
      let (Letrec_terms (tys, Zero, tms, body)) =
        process_letrec_terms ctx (Token (And, ([], None)) :: obs) Emp N.zero in
      locate (Synth (Letrec (tys, tms, body))) loc
  | _ -> invalid "let-rec"

let rec letrec_terms () =
  term Colon
    (term Coloneq (terms [ (And, Lazy (lazy (letrec_terms ()))); (In, Done_closed letrec) ]))

let letrec_tree = Closed_entry (eop_ss Let (op Rec (letrec_terms ())))

(* ********************
   Let only
 ******************** *)

let letonly : (closed, No.minus_omega_plus_one, No.nonstrict opn) notation =
  (Letonly, Prefixr No.minus_omega_plus_one)

type _ letonly_terms =
  | Letonly_terms : ('a, 'e) Raw.letonly_clauses * 'e synth located -> 'a letonly_terms

(* The types of a let-only, and its body, are processed in the context of only the variables it binds, while its bound terms are processed in the ambient context.  We accumulate the clauses in a backwards list, along with the names of the variables bound so far.  Each clause, whether ordinary or a lock or key clause, is preceded by "only" or "and", which we don't distinguish (the processor below replaces the initial "only" by "and"). *)
let rec process_letonly_terms : type a e.
    (string option, a) Bwv.t ->
    (a, e) Raw.letonly_clauses ->
    (string option, e) Bwv.t ->
    observation list ->
    a letonly_terms =
 fun ctx clauses bodyctx obs ->
  match obs with
  | Token (And, _) :: Term x :: Token (Colon, _) :: rest ->
      let x = get_var x in
      let modality, ty, tm, rest =
        match rest with
        | Term modality :: Token (Op "|", _) :: Term ty :: Token (Coloneq, _) :: Term tm :: rest ->
            (get_modality fst modality, process bodyctx ty, process ctx tm, rest)
        | Term ty :: Token (Coloneq, _) :: Term tm :: rest ->
            (locate_opt None [], process bodyctx ty, process ctx tm, rest)
        | _ -> invalid "let-only" in
      process_letonly_terms ctx (Clause (clauses, x, modality, ty, tm)) (Snoc (bodyctx, x)) rest
  | Token (And, _) :: Token (Lock, _) :: Term modality :: rest ->
      process_letonly_terms ctx (Lock_clause (clauses, get_modality fst modality)) bodyctx rest
  | Token (And, _) :: Token (Keyword_key, _) :: Term { value = Ident (key, _); loc } :: rest ->
      process_letonly_terms ctx (Key_clause (clauses, locate_opt loc key)) bodyctx rest
  | Token (And, _) :: Token (Keyword_key, _) :: Term { loc; _ } :: _ ->
      fatal ?loc (Parse_error "invalid key")
  | [ Token (In, _); Term body ] ->
      Letonly_terms (clauses, process_synth bodyctx body "body of let-only")
  | _ -> invalid "let-only"

let process_letonly ctx obs loc =
  match split_let obs with
  | Some (_, _, Token (Only, _) :: Token (Omitted, _) :: _) ->
      fatal ?loc
        (Display_only_syntax "'let only ⋯ in'. Use 'display let := definitions' to print bindings")
  | Some (_, _, Token (Only, _) :: Term _ :: Token ((Op "," | Coloneq), _) :: _) ->
      fatal ?loc
        (Display_only_syntax
           "'let only x, y ≔ ⋯ in'. Use 'display let := definitions' to print bindings")
  | Some (_, sup, Token (Only, _) :: obs) -> (
      let (Letonly_terms (clauses, body)) =
        process_letonly_terms ctx No_clauses Emp (Token (And, ([], None)) :: obs) in
      let dim =
        match sup with
        | None -> ""
        | Some (dim, _) -> dim.value in
      match dim_of_string dim with
      | Some (Any k) -> locate (Synth (Letonly (k, clauses, body))) loc
      | None -> fatal ?loc (Parse_error "invalid dimension for let-only"))
  | _ -> invalid "let-only"

(* Each clause is an ordinary one, a lock clause, or a key clause, and after each there can be another clause or the body. *)
let rec letonly_rest () = terms [ (And, Lazy (lazy (letonly_terms ()))); (In, Done_closed letonly) ]

and letonly_clause () =
  {
    empty_branch with
    ops = eops [ (Lock, letonly_rest ()); (Keyword_key, letonly_rest ()) ];
    term =
      Some
        (TokMap.singleton Colon
           (terms [ (Coloneq, letonly_rest ()); (Op "|", term Coloneq (letonly_rest ())) ], `Noss));
  }

and letonly_terms () = Inner (letonly_clause ())

(* The names of the variables bound by a let-only whose clauses are elided except for those names, "x, y ≔ ⋯". *)
let rec letonly_names () =
  terms
    [
      (Op ",", Lazy (lazy (letonly_names ()))); (Coloneq, op Omitted (op In (Done_closed letonly)));
    ]

(* The first clause can also be the omission marker "⋯", which is how a let-only is displayed with its clauses elided, or the start of a list of only the names of its variables followed by "≔ ⋯".  These are parsed only so that we can give a helpful error message about them. *)
let letonly_first_clause () =
  let clause = letonly_clause () in
  Inner
    {
      clause with
      ops =
        eops
          [
            (Lock, letonly_rest ());
            (Keyword_key, letonly_rest ());
            (Omitted, op In (Done_closed letonly));
          ];
      term =
        Option.map
          (fun t ->
            t
            |> TokMap.add (Op ",") (Lazy (lazy (letonly_names ())), `Noss)
            |> TokMap.add Coloneq (op Omitted (op In (Done_closed letonly)), `Noss))
          clause.term;
    }

let letonly_tree = Closed_entry (eop_ss Let (op Only (letonly_first_clause ())))

(* ****************************************
   Printing abstractions and let-bindings
   **************************************** *)

(* We collate multiple iterated abstractions and lets to treat together.  This function inspects the argument list of a notation, assuming it to be either an abstraction or a let-binding (including letrec), descending into its bodies to find more abstractions and let-bindings.  (It doesn't need to be told what kind of notation it is separately, since that information is contained in the tokens of the argument list.)  It accumulates the notations that it finds (including the implicit outer one, and breaking up letrec-and blocks into one entry per binding) into a heterogeneous bwd, each entry in which contains the necessary information to print that piece.  With exceptions, each such entry will appear on a line by itself in a case tree.  It also returns the innermost body.  *)
let rec get_abslets heads obs =
  match obs with
  (* Abstraction *)
  | [ Term vars; Token (Mapsto, (wsmapsto, _)); Term body ] ->
      get_abslets_of_parse (Snoc (heads, `Abs (Wrap vars, Token.Mapsto, wsmapsto))) (Wrap body)
  | [ Term vars; Token (DblMapsto, (wsmapsto, _)); Term body ] ->
      get_abslets_of_parse (Snoc (heads, `Abs (Wrap vars, DblMapsto, wsmapsto))) (Wrap body)
  (* Let-binding *)
  | (Token _ | Ss_token _) :: _ -> (
      (* First we pull off the "let", "let rec", or "and" tokens and the variable name. *)
      let toks, obs =
        match (split_let obs, obs) with
        | Some (wslet, sup, rest), _ -> (
            (* The "let" may have a superscript. *)
            let plet, wslet =
              match sup with
              | None -> (Token.pp Let, wslet)
              | Some (dim, wsdim) ->
                  ( Token.pp Let
                    ^^ pp_ws (if Display.chars () = `Unicode then `None else `Nobreak) wslet
                    ^^ pp_superscript dim,
                    wsdim ) in
            match rest with
            | Token (Rec, (wsrec, _)) :: Term x :: rest ->
                (`Var ([ (plet, wslet); (Token.pp Rec, wsrec) ], Wrap x), rest)
            (* For display only, the clauses of a let-only can be elided except for the names of the variables, "let only x, y ≔ ⋯ in".  The names are separated by commas, after which the line can break. *)
            | Token (Only, (wsonly, _)) :: Term x :: (Token ((Op "," | Coloneq), _) :: _ as rest) ->
                let rec names : type lt ls rt rs.
                    (document * Whitespace.t list * space) Bwd.t ->
                    (lt, ls, rt, rs) parse located ->
                    observation list ->
                    (document * Whitespace.t list * space) list * observation list =
                 fun acc x rest ->
                  let px, wx = pp_term x in
                  match rest with
                  | Token (Op ",", (wscomma, _)) :: Term y :: rest ->
                      names
                        (Snoc (acc, (px ^^ pp_ws `None wx ^^ Token.pp (Op ","), wscomma, `Break)))
                        y rest
                  | Token (Coloneq, (wscoloneq, _)) :: Token (Omitted, (wsomitted, _)) :: rest ->
                      ( Bwd.to_list acc
                        @ [
                            (px, wx, `Nobreak);
                            (Token.pp Coloneq, wscoloneq, `Nobreak);
                            (Token.pp Omitted, wsomitted, `Nobreak);
                          ],
                        rest )
                  | _ -> invalid "let-only" in
                let names, rest = names Emp x rest in
                ( `Elided ([ (plet, wslet, `Nobreak); (Token.pp Only, wsonly, `Nobreak) ] @ names),
                  rest )
            | Token (Only, (wsonly, _)) :: Term x :: rest ->
                (`Var ([ (plet, wslet); (Token.pp Only, wsonly) ], Wrap x), rest)
            (* A let-only can also start with a lock or key clause. *)
            | Token (Only, (wsonly, _))
              :: Token (((Lock | Keyword_key) as tok), (wstok, _))
              :: Term arg
              :: rest ->
                (`Op ([ (plet, wslet); (Token.pp Only, wsonly) ], tok, wstok, Wrap arg), rest)
            (* For display only, the clauses of a let-only can be elided entirely by an omission marker. *)
            | Token (Only, (wsonly, _)) :: Token (Omitted, (wsomitted, _)) :: rest ->
                ( `Elided
                    [
                      (plet, wslet, `Nobreak);
                      (Token.pp Only, wsonly, `Nobreak);
                      (Token.pp Omitted, wsomitted, `Nobreak);
                    ],
                  rest )
            | Term x :: rest -> (`Var ([ (plet, wslet) ], Wrap x), rest)
            | _ -> invalid "let")
        | None, Token (And, (wsand, _)) :: Term x :: rest ->
            (`Var ([ (Token.pp And, wsand) ], Wrap x), rest)
        | ( None,
            Token (And, (wsand, _))
            :: Token (((Lock | Keyword_key) as tok), (wstok, _))
            :: Term arg
            :: rest ) -> (`Op ([ (Token.pp And, wsand) ], tok, wstok, Wrap arg), rest)
        | _ -> invalid "let" in
      match toks with
      | `Elided toks -> (
          match obs with
          | [ Token (In, (wsin, _)); Term body ] ->
              get_abslets_of_parse (Snoc (heads, `Elided (toks, wsin))) (Wrap body)
          | _ -> invalid "let-only")
      (* A lock or key clause of a let-only goes on its own line. *)
      | `Op (toks, tok, wstok, arg) -> (
          let toks = toks @ [ (Token.pp tok, wstok) ] in
          match obs with
          | [ Token (In, (wsin, _)); Term body ] ->
              get_abslets_of_parse (Snoc (heads, `Op (toks, arg, Some wsin))) (Wrap body)
          | _ -> get_abslets (Snoc (heads, `Op (toks, arg, None))) obs)
      | `Var (toks, x) -> (
          (* Then we pull off the ascribed type, possibly with a modality, if any. *)
          let ty, obs =
            match obs with
            | Token (Colon, (wscolon, _))
              :: Term modality
              :: Token (Op "|", (wsbar, _))
              :: Term ty
              :: rest -> (Some (wscolon, Some (Wrap modality, wsbar), Wrap ty), rest)
            | Token (Colon, (wscolon, _)) :: Term ty :: rest -> (Some (wscolon, None, Wrap ty), rest)
            | _ -> (None, obs) in
          (* Finally we pull the bound value. *)
          match obs with
          (* If we're at an "in", this is the end of this "let". *)
          | [ Token (Coloneq, (wscoloneq, _)); Term tm; Token (In, (wsin, _)); Term body ] ->
              get_abslets_of_parse
                (Snoc (heads, `Let (toks, x, ty, wscoloneq, Wrap tm, Some wsin)))
                (Wrap body)
          (* Otherwise, we must be at an "and", so we continue inspecting this observation list. *)
          | Token (Coloneq, (wscoloneq, _)) :: Term tm :: rest ->
              get_abslets (Snoc (heads, `Let (toks, x, ty, wscoloneq, Wrap tm, None))) rest
          | _ -> invalid "let"))
  | _ -> invalid "abstraction"

(* This subroutine takes a given parsed notation and extracts its argument list, if it is either an abstraction or a let-binding, to pass back to the previous function.  *)
and get_abslets_of_parse heads (Wrap body) =
  match body.value with
  | Notn ((Abs, _), d) -> get_abslets heads (args d)
  | Notn ((Cubeabs, _), d) -> get_abslets heads (args d)
  | Notn ((Let, _), d) -> get_abslets heads (args d)
  | Notn ((Letrec, _), d) -> get_abslets heads (args d)
  | Notn ((Letonly, _), d) -> get_abslets heads (args d)
  | _ -> (heads, Wrap body)

(* Print a let-bound variable along with its parameters, if any.  Unlike when printing an ordinary application spine, we don't add any indentation, so that the parameters are aligned with a following type and value, as in "def" commands. *)
let rec pp_let_head : type lt ls rt rs.
    (lt, ls, rt, rs) parse located -> document * Whitespace.t list =
 fun x ->
  match x.value with
  | App { fn; arg; _ } ->
      let pfn, wfn = pp_let_head fn in
      let parg, warg = pp_term arg in
      (pfn ^^ group (pp_ws `Break wfn ^^ parg), warg)
  | _ -> pp_term x

(* Given the argument list of an abstraction or let-binding, convert all the prefixes to PPrint documents and arrange them for printing.  Specifically, we convert the heterogeneous list of data returned by get_abslets into a list of PPrint documents.  In addition, we split off the first few abstractions and also the last few, so that the first few can be the intro, and all the trailing abstractions and the body can be flowed together on one line if they fit, and retain the preceding whitespace of each trailing abstraction so we can decide later whether it should be breaking.  We also return the trailing whitespace and the body (as yet unprinted). *)
let pp_abslets obs :
    (Whitespace.t list option * document) list
    * document list
    * (Whitespace.t list option * document) list
    * Whitespace.t list option
    * wrapped_parse =
  let heads, body = get_abslets Emp obs in
  let introabs, abslets, trailabs, ws =
    Bwd.fold_left
      (fun (introabs, heads, trailabs, prews) abslet ->
        match abslet with
        | `Abs (Wrap vars, mapsto, wsmapsto) -> (
            let pvars, wsvars = pp_term vars in
            (* Printing a variable list as an application spine, with its hanging indent if it wraps, is just fine. *)
            let head = pvars ^^ pp_ws `Nobreak wsvars ^^ Token.pp mapsto in
            match heads with
            | Bwd.Emp -> (Snoc (introabs, (prews, head)), heads, trailabs, Some wsmapsto)
            | Snoc _ -> (introabs, heads, Snoc (trailabs, (prews, head)), Some wsmapsto))
        | `Op (toks, Wrap arg, wsin) ->
            let kws = concat_map (fun (tok, ws) -> tok ^^ pp_ws `Nobreak ws) toks in
            let parg, warg = pp_term arg in
            let pin, ws =
              match wsin with
              | Some wsin -> (group (pp_ws `Break warg ^^ Token.pp In), wsin)
              | None -> (empty, warg) in
            ( introabs,
              Snoc
                ( Bwd_extra.append heads
                    (Bwd.map (fun (ws, x) -> optional (pp_ws `Break) ws ^^ x) trailabs),
                  optional (pp_ws `Break) prews ^^ group (hang 2 (kws ^^ parg) ^^ nest 2 pin) ),
              Emp,
              Some ws )
        | `Elided (toks, wsin) ->
            (* Each break is grouped separately, so that a long list of names fills lines rather than breaking at every comma. *)
            let kws = concat_map (fun (tok, ws, space) -> tok ^^ group (pp_ws space ws)) toks in
            ( introabs,
              Snoc
                ( Bwd_extra.append heads
                    (Bwd.map (fun (ws, x) -> optional (pp_ws `Break) ws ^^ x) trailabs),
                  optional (pp_ws `Break) prews ^^ group (kws ^^ Token.pp In) ),
              Emp,
              Some wsin )
        | `Let (toks, Wrap x, ty, wscoloneq, Wrap tm, wsin) ->
            let kws = concat_map (fun (tok, ws) -> tok ^^ pp_ws `Nobreak ws) toks in
            let px, wx = pp_let_head x in
            (* The type of an explicitly typed let-binding is always displayed in term mode, with a wrapping break allowed before the colon. *)
            (* This code should be as parallel as possible with the printing of "def" commands. *)
            let gty, wty =
              match ty with
              | Some (wscolon, modality, Wrap ty) ->
                  let pty, wty = pp_term ty in
                  let pcolon =
                    match modality with
                    | Some (Wrap modality, wsbar) ->
                        let m = (get_modality Fun.id modality).value in
                        Token.pp Colon ^^ pp_modality wscolon m wsbar
                    | None -> Token.pp Colon ^^ pp_ws `Nobreak wscolon in
                  (group (pp_ws `Break wx ^^ pcolon ^^ pty), wty)
              | None -> (empty, wx) in
            let var_and_ty = group (hang 2 (kws ^^ px ^^ gty)) in
            let coloneq = pp_ws `Break wty ^^ Token.pp Coloneq ^^ pp_ws `Nobreak wscoloneq in
            let get_in wtm =
              match wsin with
              | Some wsin -> (group (pp_ws `Break wtm ^^ Token.pp In), wsin)
              | None -> (empty, wtm) in
            let head, wsin =
              if is_case tm then
                (* If the term is a case tree, we display it in case mode.  In this case, the principal breaking points are those in the term's case tree, and we group its "intro" with the let and type. *)
                let itm, ptm, wtm = pp_case (`Nontrivial wscoloneq) tm in
                let gin, wsin = get_in wtm in
                ( optional (pp_ws `Break) prews
                  ^^ group
                       (var_and_ty ^^ group (nest 2 (coloneq ^^ group (hang 2 itm))) ^^ ptm ^^ gin),
                  wsin )
              else
                (* If the term is not a case tree, then we display it in term mode, and the principal breaking points are before the colon (if any), before the coloneq, and before the "in" (though that will be rare, since "in" is so short). *)
                let ptm, wtm = pp_term tm in
                let gin, wsin = get_in wtm in
                ( optional (pp_ws `Break) prews
                  ^^ group (var_and_ty ^^ nest 2 (coloneq ^^ group (hang 2 ptm) ^^ gin)),
                  wsin ) in
            ( introabs,
              Snoc
                ( Bwd_extra.append heads
                    (Bwd.map (fun (ws, x) -> optional (pp_ws `Break) ws ^^ x) trailabs),
                  head ),
              Emp,
              Some wsin ))
      (Emp, Emp, Emp, None) heads in
  (Bwd.to_list introabs, Bwd.to_list abslets, Bwd.to_list trailabs, ws, body)

(* Print an abstraction or let-binding outside a case tree.  In this case, if it has to be linebroken, we line up all the abstractions and let-bindings, and the body below them. *)
let pp_abslet_term obs =
  let introabs, abslets, trailabs, ws, Wrap body = pp_abslets obs in
  let pbody, wsbody = pp_term body in
  ( align
      (group
         (group
            (match introabs with
            | [] -> empty
            | (absws, abs) :: introabs ->
                optional (pp_ws `Break) absws
                ^^ group (abs ^^ concat_map (fun (w, x) -> optional (pp_ws `Break) w ^^ x) introabs))
         ^^ concat abslets
         ^^
         match trailabs with
         | [] -> optional (pp_ws `Break) ws ^^ pbody
         | (absws, abs) :: trailabs ->
             optional (pp_ws `Break) absws
             (* This "group" allows all the trailing abstractions to go on one line if they fit.  Excluding the preceding whitespace from the "group" ensures that this "one line" is a *new* line relative to any preceding let-bindings.  But if there are no preceding let-bindings, then absws is None and there is no preceding break.  That is, some abstractions alone can appear without a linebreak, but when there are let-bindings too we require a linebreak before they start. *)
             ^^ group
                  (abs
                  ^^ concat_map (fun (w, x) -> optional (pp_ws `Break) w ^^ x) trailabs
                  ^^ optional (pp_ws `Break) ws
                  ^^ pbody))),
    wsbody )

(* Inside a case tree, abstractions and let-bindings go on the starting line if they all fit and then breaks afterwards.  If they don't all fit, they all break immediately to the first line of the subtree, indented as stipulated by the caller.  If there are multiple abstractions, either they all go on the first line or they all go on the first line of the subtree.  Similarly, if a sequence of lets gets linebreaked, we display them one above the other with the body also aligned:
     let x ≔ a in
     let y ≔ b in
     c
   Thus, we concatenate them with breaking whitespaces between.  In each individual let-binding, we allow flow-type breaking at the colon and coloneq and in, which then get an extra indent:
     let x
       : type
       ≔ term in
*)
let pp_abslet_case (triv : [ `Trivial | `Nontrivial of Whitespace.t list ]) obs =
  let introabs, abslets, trailabs, ws, Wrap body = pp_abslets obs in
  match trailabs with
  | [] -> (
      match abslets with
      | [] ->
          let ibody, pbody, wsbody = pp_case (`Nontrivial (Option.value ws ~default:[])) body in
          ( group
              (concat_map (fun (w, x) -> optional (pp_ws `Break) w ^^ x) introabs
              ^^ optional (pp_ws `Break) ws
              ^^ ibody),
            pbody,
            wsbody )
      | _ :: _ -> (
          let ibody, pbody, wsbody = pp_case `Trivial body in
          let lets = concat abslets ^^ optional (pp_ws `Break) ws ^^ ibody ^^ pbody in
          let newbody = nest 2 lets in
          match (introabs, triv) with
          (* A trivial caller has already placed us at the start of a line (or aligned us), so the let-bindings and body line up there without further indentation. *)
          | [], `Trivial -> (empty, lets, wsbody)
          | [], `Nontrivial _ ->
              let doc = ifflat empty (hardline ^^ blank 2) ^^ newbody in
              (empty, (if List.is_empty abslets then group doc else doc), wsbody)
          | _ :: _, _ ->
              ( group (concat_map (fun (w, x) -> optional (pp_ws `Break) w ^^ x) introabs),
                newbody,
                wsbody )))
  | (absws, abs) :: trailabs -> (
      let ibody, pbody, wsbody = pp_case (`Nontrivial (Option.value ws ~default:[])) body in
      let lets =
        concat abslets
        ^^ optional (pp_ws `Break) absws
        ^^ group
             (abs
             ^^ concat_map (fun (w, x) -> optional (pp_ws `Break) w ^^ x) trailabs
             ^^ optional (pp_ws `Break) ws
             ^^ ibody)
        ^^ pbody in
      let newbody = nest 2 lets in
      match (introabs, triv) with
      | [], `Trivial -> (empty, lets, wsbody)
      | [], `Nontrivial _ ->
          let doc = ifflat empty (hardline ^^ blank 2) ^^ newbody in
          (empty, (if List.is_empty abslets then group doc else doc), wsbody)
      | (absws, abs) :: introabs, _ -> (
          match abslets with
          | [] ->
              ( group
                  (abs
                  ^^ concat_map (fun (w, x) -> optional (pp_ws `Break) w ^^ x) introabs
                  ^^ optional (pp_ws `Break) ws
                  ^^ ibody),
                optional (pp_ws `Break) absws ^^ pbody,
                wsbody )
          | _ :: _ ->
              ( group (abs ^^ concat_map (fun (w, x) -> optional (pp_ws `Break) w ^^ x) introabs),
                optional (pp_ws `Break) absws ^^ newbody,
                wsbody )))

(* An abstraction should be printed as a case tree if its body is. *)
let abs_is_case = function
  | [ _; _; Term body ] -> is_case body
  | _ -> invalid "abstraction"

let () =
  make abs
    {
      name = "abstraction";
      tree = Open_entry (eop Mapsto (done_open abs));
      processor = (fun ctx obs loc -> process_abs `Normal ctx obs loc);
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "abstraction"));
      print_term = Some pp_abslet_term;
      print_case = Some pp_abslet_case;
      is_case = abs_is_case;
    };
  make cubeabs
    {
      name = "cube_abstraction";
      tree = Open_entry (eop DblMapsto (done_open cubeabs));
      processor = (fun ctx obs loc -> process_abs `Cube ctx obs loc);
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "cube abstraction"));
      print_term = Some pp_abslet_term;
      print_case = Some pp_abslet_case;
      is_case = abs_is_case;
    };
  make letin
    {
      name = "let";
      tree = letin_tree;
      processor = (fun ctx obs loc -> process_let ctx obs loc);
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "let"));
      print_term = Some pp_abslet_term;
      print_case = Some pp_abslet_case;
      (* However, a let-binding is always printed as a case tree. *)
      is_case = (fun _ -> true);
    };
  make letrec
    {
      name = "letrec";
      tree = letrec_tree;
      processor = process_letrec;
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "let rec"));
      print_term = Some pp_abslet_term;
      print_case = Some pp_abslet_case;
      is_case = (fun _ -> true);
    };
  make letonly
    {
      name = "letonly";
      tree = letonly_tree;
      processor = process_letonly;
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "let only"));
      print_term = Some pp_abslet_term;
      print_case = Some pp_abslet_case;
      is_case = (fun _ -> true);
    }

(* ****************************************
   Function types (dependent and non)
 **************************************** *)

type (_, _, _) identity +=
  | Arrow : (No.strict opn, No.zero, No.nonstrict opn) identity
  | DblArrow : (No.strict opn, No.zero, No.nonstrict opn) identity

let arrow : (No.strict opn, No.zero, No.nonstrict opn) notation = (Arrow, Infixr No.zero)
let dblarrow : (No.strict opn, No.zero, No.nonstrict opn) notation = (DblArrow, Infixr No.zero)

type arrow_opt = [ `Arrow of Whitespace.t list | `Noarrow | `First ]

type pi_dom =
  | Dep of {
      wsarrow : arrow_opt;
      vars : (string option located * Whitespace.t list) list;
      tok : Token.t;
      modality : (string * Whitespace.t list) located list located;
      ty : wrapped_parse;
      wslparen : Whitespace.t list;
      wscolon : Whitespace.t list;
      wsbar : Whitespace.t list;
      wsrparen : Whitespace.t list;
      loc : Asai.Range.t option;
      implicit : [ `Implicit | `Explicit ];
    }
  | Nondep of { wsarrow : arrow_opt; tok : Token.t; ty : wrapped_parse }

(* Inspect 'doms', expecting it to be of the form (x:A)(y:B) etc, and produce a list of variables with types, prepending that list onto the front of the given accumulation list, with the first one having an arrow attached (before it front) if 'wsarrow' is given.  If it isn't of that form, interpret it as the single domain type of a non-dependent function-type and cons it onto the list. *)
let get_pi_args : type lt ls rt rs.
    Token.t -> arrow_opt -> (lt, ls, rt, rs) parse located -> pi_dom list -> pi_dom list =
 fun tok wsarrow doms accum ->
  let open Monad.Ops (Monad.Maybe) in
  let rec go : type lt ls rt rs. (lt, ls, rt, rs) parse located -> pi_dom list -> pi_dom list option
      =
   fun { value; loc } accum ->
    let make_dep ?(modality = locate_opt None []) ?(wsbar = []) wsarrow vars tok ldelim wslparen
        wscolon ty rdelim wsrparen =
      let implicit =
        match (ldelim, rdelim) with
        | Token.LParen, Token.RParen -> `Explicit
        | LBrace, RBrace -> `Implicit
        | _ -> invalid "asclam delimiters" in
      Dep { wsarrow; vars; tok; modality; ty; wslparen; wscolon; wsbar; wsrparen; loc; implicit }
    in
    let of_notn : type l t r. arrow_opt -> (l, t, r) identity -> _ -> _ =
     fun wsarrow ident n ->
      match ident with
      | AscVar -> (
          match args n with
          | [
           Token (ldelim, (wslparen, _));
           Term xs;
           Token (Colon, (wscolon, _));
           Term ty;
           Token (rdelim, (wsrparen, _));
          ] ->
              let* vars = process_var_list xs [] in
              return
                (make_dep wsarrow vars tok ldelim wslparen wscolon (Wrap ty) rdelim wsrparen
                :: accum)
          | [
           Token (ldelim, (wslparen, _));
           Term xs;
           Token (Colon, (wscolon, _));
           Term modality;
           Token (Op "|", (wsbar, _));
           Term ty;
           Token (rdelim, (wsrparen, _));
          ] ->
              let* vars = process_var_list xs [] in
              return
                (make_dep wsarrow vars tok ldelim wslparen wscolon
                   ~modality:(get_modality Fun.id modality) ~wsbar (Wrap ty) rdelim wsrparen
                :: accum)
          | _ -> None)
      | _ -> None in
    match value with
    | Notn ((ident, _), n) -> of_notn wsarrow ident n
    | App { fn; arg = { value = Notn ((ident, _), n); _ }; _ } ->
        let* res = of_notn `Noarrow ident n in
        go fn res
    | _ -> None in
  match go doms accum with
  | Some result -> result
  | None -> Nondep { wsarrow; tok; ty = Wrap doms } :: accum

(* Get all the domains, dimension, and eventual codomain from a right-associated iterated function-type. *)
let rec get_pi :
    arrow_opt ->
    observation list ->
    pi_dom list * Whitespace.t list * (string located * Whitespace.t list) * wrapped_parse =
 fun prev_arr obs ->
  match obs with
  | [ Term doms; Ss_token ((Arrow, (wsarrow, _)), dims); Term cod ] ->
      let dim =
        match dims with
        | [] -> (locate_opt None "", [])
        | [ (dim, wsdim) ] -> (dim, wsdim)
        | _ -> invalid "arrow 1" in
      let vars, ws, cod =
        match cod.value with
        | Notn ((Arrow, _), n) ->
            let vars, ws, coddim, evcod = get_pi (`Arrow wsarrow) (args n) in
            if coddim = dim then (vars, ws, evcod) else ([], wsarrow, Wrap cod)
        | _ -> ([], wsarrow, Wrap cod) in
      (get_pi_args Arrow prev_arr doms vars, ws, dim, cod)
  | [ Term doms; Token (DblArrow, (wsarrow, _)); Term cod ] ->
      let vars, ws, cod =
        match cod.value with
        | Notn ((DblArrow, _), n) ->
            let vars, ws, _, evcod = get_pi (`Arrow wsarrow) (args n) in
            (vars, ws, evcod)
        | _ -> ([], wsarrow, Wrap cod) in
      (get_pi_args DblArrow prev_arr doms vars, ws, (locate_opt None "", []), cod)
  | _ -> invalid "arrow 2"

(* Given the variables with domains and the codomain of an ordinary (not higher) pi-type, process it into a raw term. *)
let rec process_pi : type n lt ls rt rs.
    (string option, n) Bwv.t ->
    [ `Lower | `Higher ] ->
    pi_dom list ->
    (lt, ls, rt, rs) parse located ->
    n check located =
 fun ctx higher doms cod ->
  match doms with
  | [] -> process ctx cod
  | Nondep { ty = Wrap dom; _ } :: doms -> (
      (* Non-dependent function notations cannot be modal. *)
      let modality = locate_opt None [] in
      let cdom = process ctx dom in
      let ctx = Bwv.snoc ctx None in
      let cod = process_pi ctx higher doms cod in
      let loc = Range.merge_opt cdom.loc cod.loc in
      match (higher, cdom.value, cod.value) with
      | `Lower, _, _ -> { value = Synth (Pi ([ locate_opt None None ], modality, cdom, cod)); loc }
      | `Higher, Synth sdom, Synth scod ->
          {
            value =
              Synth
                (HigherPi
                   ( [ locate_opt None None ],
                     modality,
                     locate_opt cdom.loc sdom,
                     locate_opt cod.loc scod ));
            loc;
          }
      | `Higher, Synth _, _ ->
          fatal ?loc:cod.loc (Nonsynthesizing "codomain of higher function type")
      | `Higher, _, _ -> fatal ?loc:cdom.loc (Nonsynthesizing "domain of higher function type"))
  | Dep { vars = (x, _) :: xs; modality; ty = Wrap dom; loc; implicit = `Explicit; _ } :: doms -> (
      (* A pi-type binds all the variables of a group at once, so that their shared domain is processed only once, in the scope outside all of them. *)
      let cdom = process ctx dom in
      let (Pi_vars (names, ctx)) = pi_vars ctx x xs in
      let cod = process_pi ctx higher doms cod in
      let loc = Range.merge_opt loc cod.loc in
      let modality = process_modality modality in
      match (higher, cdom.value, cod.value) with
      | `Lower, _, _ -> { value = Synth (Pi (names, modality, cdom, cod)); loc }
      | `Higher, Synth sdom, Synth scod ->
          {
            value =
              Synth (HigherPi (names, modality, locate_opt cdom.loc sdom, locate_opt cod.loc scod));
            loc;
          }
      | `Higher, Synth _, _ ->
          fatal ?loc:cod.loc (Nonsynthesizing "codomain of higher function type")
      | `Higher, _, _ -> fatal ?loc:cdom.loc (Nonsynthesizing "domain of higher function type"))
  | Dep { vars = []; implicit = `Explicit; _ } :: doms -> process_pi ctx higher doms cod
  | Dep { implicit = `Implicit; _ } :: _ -> fatal (Unimplemented "general implicit function-types")

(* One group of domains for an instantiated higher pi-type: a telescope consisting of the implicit boundary domains and ending with the (first) explicit primary domain.  The number of domains needed is not known until typechecking time (it is determined by the modality, which can't be parsed until the modes are known), so we just collect them all in a telescope; but the *grouping* into successive higher pi-types is visible at parse time, since each group consists of implicit domains followed by a single explicit one. *)
type _ higher_dom_group =
  | Higher_dom_group :
      ('n, 'b, 'nb) tel
      (* Other variables sharing the type of the primary domain (see Raw.InstHigherPi). *)
      * ('nb, 'c, 'nbc) Indexed.Namevec.t
      * (string option, 'nbc) Bwv.t
      * pi_dom list
      * Asai.Range.t option
      -> 'n higher_dom_group

(* A possibly-empty list of variables, as a Namevec, together with the scope extended by them. *)
type _ some_vars =
  | Some_vars : ('n, 'c, 'nc) Indexed.Namevec.t * (string option, 'nc) Bwv.t -> 'n some_vars

let rec some_vars : type n.
    (string option, n) Bwv.t -> (string option located * Whitespace.t list) list -> n some_vars =
 fun ctx xs ->
  match xs with
  | [] -> Some_vars ([], ctx)
  | (x, _) :: xs ->
      let (Some_vars (names, ctx)) = some_vars (Bwv.snoc ctx x.value) xs in
      Some_vars (x :: names, ctx)

let rec process_higher_dom_group : type n.
    (string option, n) Bwv.t -> pi_dom list -> Asai.Range.t option -> n higher_dom_group =
 fun ctx doms loc ->
  match doms with
  | [] ->
      fatal
        (Unexpected_implicitness
           (`Implicit, "domain", "the primary domain of a higher function-type must be explicit"))
  | Dep { vars = (x, _) :: xs; modality; ty = Wrap dom; loc = xloc; implicit; _ } :: rest -> (
      (* The other variables of a group share its type, which we process only once, in the scope outside all of them. *)
      let cdom = process ctx dom in
      let loc =
        match loc with
        | Some loc -> Some loc
        | None -> xloc in
      let modality = process_modality modality in
      match implicit with
      | `Explicit ->
          (* The primary domain ends the group, so any other variables sharing its type become further pi-types with only a primary domain. *)
          let (Some_vars (names, newctx)) = some_vars (Bwv.snoc ctx x.value) xs in
          Higher_dom_group (Ext (x, modality, cdom, Emp), names, newctx, rest, loc)
      | `Implicit ->
          let (Higher_dom_group (tele, names, newctx, rest2, loc2)) =
            process_higher_dom_same (Bwv.snoc ctx x.value) xs rest loc in
          Higher_dom_group (Ext (x, modality, cdom, tele), names, newctx, rest2, loc2))
  | _ -> invalid "higher pi"

and process_higher_dom_same : type n.
    (string option, n) Bwv.t ->
    (string option located * Whitespace.t list) list ->
    pi_dom list ->
    Asai.Range.t option ->
    n higher_dom_group =
 fun ctx xs doms loc ->
  match xs with
  | [] -> process_higher_dom_group ctx doms loc
  | (x, _) :: xs ->
      let (Higher_dom_group (tele, names, newctx, rest, loc)) =
        process_higher_dom_same (Bwv.snoc ctx x.value) xs doms loc in
      Higher_dom_group (Same (x, tele), names, newctx, rest, loc)

let rec process_inst_higher_pi : type n lt ls rt rs m.
    (string option, n) Bwv.t ->
    m D.pos ->
    pi_dom list ->
    (lt, ls, rt, rs) parse located ->
    n check located =
 fun ctx dim doms cod ->
  match doms with
  | [] -> process ctx cod
  | _ :: _ ->
      let (Higher_dom_group (tele, names, newctx, doms, loc)) =
        process_higher_dom_group ctx doms None in
      let cod = process_inst_higher_pi newctx dim doms cod in
      let loc = Range.merge_opt loc cod.loc in
      { value = Synth (InstHigherPi (dim, tele, names, cod)); loc }

(* Pretty-print the domains of a right-associated iterated function-type that may mix dependent and non-dependent arguments.  Each argument is preceded by an arrow if its wsarrow is given; pi_doms ensures these go in the right place.  If linebreaked, the eventual codomain with its arrow goes on a line by itself with hanging indent, and then the domains are flowed with their own hanging indent.  Arrows never come at the beginnings of lines.  *)

(* This function prints only the domains. *)
let pp_doms : pi_dom list -> document * Whitespace.t list =
 fun doms ->
  let doc, ws =
    List.fold_left
      (fun (acc, prews) dom ->
        let tok, wsarrow, (pty, wty) =
          match dom with
          | Dep
              {
                wsarrow;
                vars;
                tok;
                modality;
                ty = Wrap ty;
                wslparen;
                wscolon;
                wsbar;
                wsrparen;
                implicit;
                loc = _;
              } ->
              let pvars, wvars =
                List.fold_left
                  (fun (acc, prews) ((x : string option located), wx) ->
                    ( acc
                      ^^ group
                           (optional (pp_ws `Break) prews
                           ^^ Option.fold ~some:utf8string ~none:(Token.pp Underscore) x.value),
                      Some wx ))
                  (empty, None) vars in
              let pty, wty = pp_term ty in
              ( tok,
                wsarrow,
                ( group
                    (Token.pp (if implicit = `Implicit then LBrace else LParen)
                    ^^ pp_ws `None wslparen
                    ^^ hang 2 pvars
                    ^^ optional (pp_ws `Break) wvars
                    ^^ Token.pp Colon
                    ^^ pp_modality wscolon modality.value wsbar
                    ^^ pty
                    ^^ pp_ws `None wty
                    ^^ Token.pp (if implicit = `Implicit then RBrace else RParen)),
                  wsrparen ) )
          | Nondep { wsarrow; tok; ty = Wrap ty } -> (tok, wsarrow, pp_term ty) in
        let doc, ws =
          match wsarrow with
          | `Arrow wsarrow ->
              ( optional (pp_ws `Nobreak) prews ^^ Token.pp tok ^^ pp_ws `Break wsarrow ^^ pty,
                Some wty )
          | `Noarrow | `First -> (optional (pp_ws `Break) prews ^^ pty, Some wty) in
        (acc ^^ group doc, ws))
      (empty, None) doms in
  (doc, ws <|> Anomaly "missing ws in pp_doms")

let pp_pi arrow obs =
  let doms, wsarrow, (dim, wsdim), Wrap cod = get_pi `First obs in
  let pdom, wdom = pp_doms doms in
  let pcod, wcod = pp_term cod in
  let dim, wsdim =
    if dim.value = "" then (empty, wsarrow)
    else
      ( pp_ws (if Display.chars () = `Unicode then `None else `Nobreak) wsarrow ^^ pp_superscript dim,
        wsdim ) in
  ( group
      (align
         (pdom
         ^^ pp_ws `Break wdom
         ^^ Token.pp arrow
         ^^ dim
         ^^ hang 2 (pp_ws `Nobreak wsdim ^^ pcod))),
    wcod )

let () =
  make arrow
    {
      name = "arrow";
      tree = Open_entry (TokMap.singleton Arrow (done_open arrow, `Ss));
      processor =
        (fun ctx obs _loc ->
          (* We don't need the loc parameter here, since we can reconstruct the location of each pi-type from its arguments. *)
          let doms, _, (dim, _), Wrap cod = get_pi `First obs in
          match dim_of_string dim.value with
          | Some (Any m) -> (
              match D.compare_zero m with
              | Zero -> process_pi ctx `Lower doms cod
              | Pos dim -> process_inst_higher_pi ctx dim doms cod)
          | None -> fatal (Parse_error "invalid dimension for function type"));
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "arrow"));
      print_term = Some (pp_pi Arrow);
      (* Function-types are never part of case trees. *)
      print_case = None;
      is_case = (fun _ -> false);
    };
  make dblarrow
    {
      name = "dblarrow";
      tree = Open_entry (eop DblArrow (done_open dblarrow));
      processor =
        (fun ctx obs _loc ->
          let doms, _, _, Wrap cod = get_pi `First obs in
          process_pi ctx `Higher doms cod);
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "double arrow"));
      print_term = Some (pp_pi DblArrow);
      print_case = None;
      is_case = (fun _ -> false);
    }

(* ********************
   Coloneq
 ******************** *)

(* Coloneq is an auxiliary notation only used as a sub-notation of others.  Its identity is declared above, with let-binding. *)

let () =
  make coloneq
    {
      name = "coloneq";
      tree = Open_entry (eop Coloneq (done_open coloneq));
      processor = (fun _ _ -> fatal (Parse_error "bare colon-equals"));
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "colon-equals"));
      print_term =
        Some
          (fun obs ->
            match obs with
            | [ Term x; Token (Coloneq, (wscoloneq, _)); Term body ] ->
                let px, wx = pp_term x in
                let pbody, wbody = pp_term body in
                ( group
                    (px ^^ pp_ws `Break wx ^^ Token.pp Coloneq ^^ pp_ws `Nobreak wscoloneq ^^ pbody),
                  wbody )
            | _ -> invalid "tuple (coloneq term)");
      (* This is used when printing labeled fields of a tuple in case mode. *)
      print_case =
        Some
          (* Always nontrivial *)
          (fun _triv obs ->
            match obs with
            | [ Term x; Token (Coloneq, (wscoloneq, _)); Term body ] ->
                let px, wx = pp_term x in
                let ibody, pbody, wbody = pp_case (`Nontrivial wscoloneq) body in
                ( group
                    (px ^^ pp_ws `Break wx ^^ Token.pp Coloneq ^^ pp_ws `Nobreak wscoloneq ^^ ibody),
                  pbody,
                  wbody )
            | _ -> invalid "tuple (coloneq case)");
      is_case = (fun _ -> false);
    }

(* ********************
   Tuples
 ******************** *)

(* The notation for tuples is "( x ≔ M, y ≔ N, z ≔ P )".  The parentheses don't conflict with ordinary parentheses, since ≔ and , are not term-forming operators all by themselves.  The 0-ary tuple "()" is included, and also doesn't conflict since ordinary parentheses must contain a term.  We also allow some of the components of the tuple to be unlabeled, as in "(M, N, P)"; these are assigned to the fields that don't have a corresponding labeled component in the order they appear in the record type.  The only thing that's not allowed is an unlabeled 1-tuple "(M)" without trailing comma, since that would conflict with ordinary parentheses, but "(M,)" works, as does "(_ ≔ M)". *)

let rec tuple_fields () =
  Inner
    {
      empty_branch with
      ops = singleton RParen (Done_closed Postprocess.parens);
      term =
        Some
          (oflist
             [ (Op ",", Lazy (lazy (tuple_fields ()))); (RParen, Done_closed Postprocess.parens) ]);
    }

(* Split in cases based on whether an instance of 'parens' is a tuple or just parentheses.  In the former case, we return the interior term; in the latter we strip off the starting parentheses. *)
let parens_case :
    observation list ->
    [ `Parens of Whitespace.t list * wrapped_parse * Whitespace.t list
    | `Tuple of Whitespace.t list * observation list ] = function
  (* Tuple starting with a labeled term *)
  | Token (LParen, (wslparen, _)) :: (Term { value = Notn ((Coloneq, _), _); _ } :: _ as obs) ->
      `Tuple (wslparen, obs)
  (* Ordinary parentheses (around an unlabeled term!) *)
  | [ Token (LParen, (wslparen, _)); Term body; Token (RParen, (wsrparen, _)) ] ->
      `Parens (wslparen, Wrap body, wsrparen)
  (* Other tuple *)
  | Token (LParen, (wslparen, _)) :: obs -> `Tuple (wslparen, obs)
  | _ -> invalid "tuple (parens)"

(* Process a component of a tuple or comatch, which may be a dot "." asserting that its field is modally filtered away. *)
let process_component : type n lt ls rt rs.
    (string option, n) Bwv.t -> (lt, ls, rt, rs) parse located -> n check option located =
 fun ctx tm ->
  match tm.value with
  | Notn ((Dot, _), _) -> locate_opt tm.loc None
  | _ -> locate_map Option.some (process ctx tm)

let rec process_tuple : type n.
    ((string * string list) option located * [ `Normal | `Cube ] located * n check option located)
    Bwd.t ->
    (string option, n) Bwv.t ->
    observation list ->
    Asai.Range.t option ->
    n check located =
 fun flds ctx obs loc ->
  match obs with
  (* Got all the fields *)
  | [ Token (RParen, _) ] -> { value = Raw.Struct (Eta, flds); loc }
  (* Comma ending the previous field *)
  | Token (Op ",", _) :: obs -> process_tuple flds ctx obs loc
  (* Labeled field *)
  | Term { value = Notn ((Coloneq, _), n); _ } :: obs -> (
      match args n with
      | [ Term { value = Ident ([ fld ], _); loc = xloc }; Token (Coloneq, _); Term tm ]
        when Lexer.valid_field fld ->
          let tm = process_component ctx tm in
          (* Duplicate fields are reported when typechecking, so that other errors can be reported too. *)
          process_tuple
            (* Tuples have no higher fields, so the bwd of strings labeling a dimension is always empty. *)
            (Snoc (flds, (locate_opt xloc (Some (fld, [])), locate_opt None `Normal, tm)))
            ctx obs loc
      | [ Term { value = Placeholder _; loc = xloc }; Token (Coloneq, _); Term tm ] ->
          let tm = process_component ctx tm in
          process_tuple
            (Snoc (flds, (locate_opt xloc None, locate_opt None `Normal, tm)))
            ctx obs loc
      | [ Term x; Token (Coloneq, _); _ ] -> fatal ?loc:x.loc Invalid_field_in_tuple
      | _ -> invalid "tuple (process labeled)")
  (* Unlabeled field *)
  | Term tm :: obs ->
      let tm = process_component ctx tm in
      process_tuple (Snoc (flds, (locate_opt None None, locate_opt None `Normal, tm))) ctx obs loc
  | _ -> invalid "tuple (process)"

(* A tuple pattern in a match.  Its components are labeled or unlabeled as in a tuple, and can be a dot "." for a modally filtered field.  An unlabeled component is given the location of its pattern as the location of its (missing) label, for error reporting. *)
let rec tuple_match_pattern (acc : (string option located * Matchpattern.t option) Bwd.t)
    (obs : observation list) (loc : Asai.Range.t option) : Matchpattern.t =
  let component : type lt ls rt rs. (lt, ls, rt, rs) parse located -> Matchpattern.t option =
   fun pat ->
    match pat.value with
    | Notn ((Dot, _), _) -> None
    | _ -> Some (Postprocess.get_pattern pat) in
  match obs with
  | [ Token (RParen, _) ] -> Tuple (locate_opt loc (Bwd.to_list acc))
  | Token (Op ",", _) :: obs -> tuple_match_pattern acc obs loc
  | Term { value = Notn ((Coloneq, _), n); _ } :: obs -> (
      match args n with
      | [ Term { value = Ident ([ fld ], _); loc = xloc }; Token (Coloneq, _); Term pat ]
        when Lexer.valid_field fld ->
          (* As for tuples, duplicate labels are reported when typechecking. *)
          tuple_match_pattern (Snoc (acc, (locate_opt xloc (Some fld), component pat))) obs loc
      | [ Term { value = Placeholder _; _ }; Token (Coloneq, _); Term pat ] ->
          tuple_match_pattern (Snoc (acc, (locate_opt pat.loc None, component pat))) obs loc
      | [ Term x; Token (Coloneq, _); _ ] -> fatal ?loc:x.loc Invalid_field_in_tuple
      | _ -> invalid "tuple pattern")
  | Term pat :: obs ->
      tuple_match_pattern (Snoc (acc, (locate_opt pat.loc None, component pat))) obs loc
  | _ -> invalid "tuple pattern"

let rec pp_tuple_fields first prews accum obs : document * Whitespace.t list =
  let prews =
    match Display.spacing () with
    | `Wide -> optional (pp_ws `Break) prews
    | `Narrow -> optional (pp_ws `Cut) prews in
  match obs with
  (* No more terms.  This includes empty tuples.  (Empty tuples can't contain a comma.) *)
  | [ Token (RParen, (wsrparen, _)) ] -> (accum ^^ prews ^^ Token.pp RParen, wsrparen)
  (* Last term, without a trailing comma.  Don't add one. *)
  | [ Term tm; Token (RParen, (wsrparen, _)) ] ->
      let itm, ptm, wtm = pp_case `Trivial tm in
      let doc = itm ^^ ptm ^^ pp_ws `None wtm ^^ Token.pp RParen in
      (accum ^^ prews ^^ doc, wsrparen)
  (* Last term, with an unnecessary trailing comma (that is, not a 1-tuple or the entry is labeled).  Remove it, but keep its whitespace. *)
  | [ Term tm; Token (Op ",", (wscomma, _)); Token (RParen, (wsrparen, _)) ] when not first ->
      let itm, ptm, wtm = pp_case `Trivial tm in
      let doc = itm ^^ ptm ^^ pp_ws `None wtm ^^ pp_ws `None wscomma ^^ Token.pp RParen in
      (accum ^^ prews ^^ doc, wsrparen)
  | [
   Term ({ value = Notn ((Coloneq, _), _); _ } as tm);
   Token (Op ",", (wscomma, _));
   Token (RParen, (wsrparen, _));
  ] ->
      let itm, ptm, wtm = pp_case `Trivial tm in
      let doc = itm ^^ ptm ^^ pp_ws `None wtm ^^ pp_ws `None wscomma ^^ Token.pp RParen in
      (accum ^^ prews ^^ doc, wsrparen)
  (* Last term, with a necessary trailing comma.  Keep it. *)
  | [ Term tm; Token (Op ",", (wscomma, _)); Token (RParen, (wsrparen, _)) ] ->
      let itm, ptm, wtm = pp_case `Trivial tm in
      let doc =
        itm ^^ ptm ^^ pp_ws `None wtm ^^ Token.pp (Op ",") ^^ pp_ws `None wscomma ^^ Token.pp RParen
      in
      (accum ^^ prews ^^ doc, wsrparen)
  (* Non-last term, with a comma after it.  Keep the comma, of course. *)
  | Term tm :: Token (Op ",", (wscomma, _)) :: obs ->
      let itm, ptm, wtm = pp_case `Trivial tm in
      let doc = itm ^^ ptm ^^ pp_ws `None wtm ^^ Token.pp (Op ",") in
      pp_tuple_fields false (Some wscomma) (accum ^^ prews ^^ doc) obs
  | Term _ :: Token (tok, _) :: _ ->
      invalid
        (Printf.sprintf "tuple (pp, Term, Token %s, length %d)" (Token.to_string tok)
           (List.length obs))
  | Term _ :: _ -> invalid (Printf.sprintf "tuple (pp, Term, length %d)" (List.length obs))
  | Token (tok, _) :: _ | Ss_token ((tok, _), _) :: _ ->
      invalid
        (Printf.sprintf "tuple (pp, Ss_token %s, length %d)" (Token.to_string tok) (List.length obs))
  | [] -> invalid (Printf.sprintf "tuple (pp, length %d)" (List.length obs))

let pp_tuple_term obs =
  match parens_case obs with
  | `Tuple (wslparen, obs) ->
      let doc, ws = pp_tuple_fields true None (pp_ws `None wslparen) obs in
      (Token.pp LParen ^^ group (align doc), ws)
  | `Parens (wslparen, Wrap body, wsrparen) ->
      let pbody, wbody = pp_term body in
      ( group
          (Token.pp LParen
          ^^ align (pp_ws `None wslparen ^^ pbody ^^ pp_ws `None wbody ^^ Token.pp RParen)),
        wsrparen )

let pp_tuple_case (triv : [ `Trivial | `Nontrivial of Whitespace.t list ]) obs =
  match parens_case obs with
  | `Tuple (wslparen, obs) -> (
      match obs with
      (* For an empty tuple, we put everything in the intro. *)
      | [ Token (RParen, (wsrparen, _)) ] ->
          (Token.pp LParen ^^ pp_ws `None wslparen ^^ Token.pp RParen, empty, wsrparen)
      | _ -> (
          let doc, ws = pp_tuple_fields true None empty obs in
          match triv with
          | `Trivial -> (Token.pp LParen, group (align (pp_ws `None wslparen ^^ doc)), ws)
          | `Nontrivial _ -> (Token.pp LParen, group (nest 2 (pp_ws `Cut wslparen ^^ doc)), ws)))
  | `Parens (wslparen, Wrap body, wsrparen) ->
      (* If the body isn't a case tree, we print it as a "trivial" one, since otherwise it could have a break between the opening parenthesis and the beginning of the body, leaving the parenthesis alone on a line. *)
      let triv = if is_case body then `Nontrivial wslparen else `Trivial in
      let ibody, pbody, wbody = pp_case triv body in
      ( Token.pp LParen ^^ pp_ws `None wslparen ^^ ibody,
        pbody ^^ pp_ws `None wbody ^^ Token.pp RParen,
        wsrparen )

let () =
  make Postprocess.parens
    {
      name = "parens/tuple";
      tree = Closed_entry (eop LParen (tuple_fields ()));
      processor =
        (fun ctx obs loc ->
          match parens_case obs with
          | `Tuple (_, obs) -> process_tuple Emp ctx obs loc
          | `Parens (_, Wrap body, _) -> process ctx body);
      (* Parentheses can appear in patterns and we just look through them, while a tuple is a tuple pattern. *)
      pattern =
        (fun obs loc ->
          match parens_case obs with
          | `Parens (_, Wrap body, _) -> Postprocess.get_pattern body
          | `Tuple (_, obs) -> tuple_match_pattern Emp obs loc);
      print_term = Some pp_tuple_term;
      print_case = Some pp_tuple_case;
      (* A tuple is always printed like a case tree, even if it isn't one, because that looks best when it goes over multiple lines.  But parentheses are only printed as a case tree if the term inside is a case tree. *)
      is_case =
        (fun obs ->
          match parens_case obs with
          | `Tuple _ -> true
          | `Parens (_, Wrap body, _) -> is_case body);
    }

(* ********************
   Dot
 ******************** *)

(* A dot is an auxiliary notation used for refutation branches and nullary applications.  It was defined in postprocess.ml. *)

let () =
  make Postprocess.dot
    {
      name = "dot";
      tree = Closed_entry (eop Dot (Done_closed Postprocess.dot));
      processor = (fun _ _ _ -> fatal (Parse_error "bare dot"));
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "dot"));
      print_term =
        Some
          (function
          | [ Token (Dot, (wsdot, _)) ] -> (Token.pp Dot, wsdot)
          | _ -> invalid "dot");
      print_case = None;
      is_case = (fun _ -> false);
    }

(* ********************
   Attributes
   ******************** *)

(* Several "case" notations (sig, codata, data) admit attributes written #(...) after the keyword.  Each attribute group contains either a multiword string attribute like #(transparent labeled), or a valued attribute like #(variables ≔ x,y,z).  This tree combinator allows any number of attribute groups before continuing with the given branch. *)
let rec attributes rest () =
  let r = rest () in
  {
    r with
    ops =
      TokMap.add (Op "#")
        ( op LParen
            (terms
               [
                 (RParen, Lazy (lazy (Inner (attributes rest ()))));
                 (Coloneq, Lazy (lazy (attribute_values rest ())));
                 (Pluseq, Lazy (lazy (attribute_values rest ())));
               ]),
          `Noss )
        r.ops;
  }

and attribute_values rest () =
  terms
    [
      (Op ",", Lazy (lazy (attribute_values rest ())));
      (RParen, Lazy (lazy (Inner (attributes rest ()))));
    ]

(* Extract the attribute groups from the beginning of an observation list, as a list of multiword names with optional value lists.  A valued attribute records whether its values were given with ≔ (replacing any global defaults, [`Replace]) or with ⩲ (prepended to the global defaults, [`Prepend]). *)
let rec get_attributes :
    observation list ->
    (string list * (wrapped_parse list * [ `Replace | `Prepend ]) option * Asai.Range.t option) list
    * observation list =
 fun obs ->
  match obs with
  | Token (Op "#", _) :: Token (LParen, _) :: Term attr :: rest -> (
      let strs = Postprocess.strings_of_term attr.value in
      match rest with
      | Token (RParen, _) :: rest ->
          let attrs, rest = get_attributes rest in
          ((strs, None, attr.loc) :: attrs, rest)
      | Token (((Coloneq | Pluseq) as sep), _) :: rest ->
          let mode = if sep = Pluseq then `Prepend else `Replace in
          let vals, rest = get_attribute_values rest in
          let attrs, rest = get_attributes rest in
          ((strs, Some (vals, mode), attr.loc) :: attrs, rest)
      | _ -> invalid "attribute")
  | _ -> ([], obs)

and get_attribute_values : observation list -> wrapped_parse list * observation list =
 fun obs ->
  match obs with
  | Term v :: Token (Op ",", _) :: rest ->
      let vals, rest = get_attribute_values rest in
      (Wrap v :: vals, rest)
  | Term v :: Token (RParen, _) :: rest -> ([ Wrap v ], rest)
  | _ -> invalid "attribute"

(* Allow attribute groups at the beginning of a tree. *)
let rec with_attributes : type t s. (t, s) tree -> (t, s) tree = function
  | Inner b -> Inner (attributes (fun () -> b) ())
  | Lazy t -> Lazy (lazy (with_attributes (Lazy.force t)))
  | _ -> fatal (Anomaly "with_attributes requires an Inner tree")

(* When the unparser displays the definition of a metavariable, it marks the outermost case-tree-only constructs (such as matches, comatches, or canonical types) with the attribute #(gen), since if the user copies and re-enters it, it will be generative and won't be equal to the original.  The only effect of this attribute when parsing is a warning. *)
let process_gen_attribute (strs : string list) vals loc : bool =
  match (strs, vals) with
  | [ "gen" ], None ->
      emit ?loc Generative_copy;
      true
  | _ -> false

(* Strip and process the attributes following the initial token of the observations of a case tree construct that has no attributes other than 'gen'. *)
let strip_gen_attributes : observation list -> observation list = function
  | first :: obs ->
      let attrs, obs = get_attributes obs in
      List.iter
        (fun (strs, vals, loc) ->
          if not (process_gen_attribute strs vals loc) then fatal ?loc Unrecognized_attribute)
        attrs;
      first :: obs
  | [] -> []

(* Print the attribute groups at the beginning of an observation list, appended to the given document with the given whitespace pending before them.  Returns the extended document, the pending whitespace after it, and the remaining observations. *)
let rec pp_attributes (accum : document) (prews : Whitespace.t list) (obs : observation list) :
    document * Whitespace.t list * observation list =
  match obs with
  | Token (Op "#", (wshash, _)) :: Token (LParen, (wslattr, _)) :: Term attr :: rest -> (
      let pattr, wattr = pp_term attr in
      let start =
        Token.pp (Op "#") ^^ pp_ws `None wshash ^^ Token.pp LParen ^^ pp_ws `None wslattr ^^ pattr
      in
      match rest with
      | Token (RParen, (wsrattr, _)) :: rest ->
          pp_attributes
            (accum ^^ group (pp_ws `Break prews ^^ start ^^ pp_ws `None wattr ^^ Token.pp RParen))
            wsrattr rest
      | Token (((Coloneq | Pluseq) as sep), (wssep, _)) :: rest ->
          let vals, wsrattr, rest = pp_attribute_values empty rest in
          pp_attributes
            (accum
            ^^ group
                 (pp_ws `Break prews
                 ^^ start
                 ^^ pp_ws `Nobreak wattr
                 ^^ Token.pp sep
                 ^^ pp_ws `Nobreak wssep
                 ^^ vals
                 ^^ Token.pp RParen))
            wsrattr rest
      | _ -> invalid "attribute")
  | _ -> (accum, prews, obs)

and pp_attribute_values (accum : document) (obs : observation list) :
    document * Whitespace.t list * observation list =
  match obs with
  | Term v :: Token (Op ",", (wscomma, _)) :: rest ->
      let pv, wv = pp_term v in
      pp_attribute_values
        (accum ^^ pv ^^ pp_ws `None wv ^^ Token.pp (Op ",") ^^ pp_ws `Nobreak wscomma)
        rest
  | Term v :: Token (RParen, (wsrparen, _)) :: rest ->
      let pv, wv = pp_term v in
      (accum ^^ pv ^^ pp_ws `None wv, wsrparen, rest)
  | _ -> invalid "attribute"

(* ********************
   Matches
 ******************** *)

(* Parsing for implicit matches, explicit (including nondependent) matches, and pattern-matching lambdas shares some code. *)

type (_, _, _) identity +=
  | Implicit_match : (closed, No.plus_omega, closed) identity
  | Explicit_match : (closed, No.plus_omega, closed) identity
  | Matchlam : (closed, No.plus_omega, closed) identity

let implicit_mtch : (closed, No.plus_omega, closed) notation = (Implicit_match, Outfix)
let explicit_mtch : (closed, No.plus_omega, closed) notation = (Explicit_match, Outfix)
let mtchlam : (closed, No.plus_omega, closed) notation = (Matchlam, Outfix)

(* Here are the basic match notation trees. *)

let rec mtch_branches notn bar_ok end_ok comma_ok =
  Inner
    {
      empty_branch with
      ops =
        oflist
          ((if end_ok then [ (Token.RBracket, Done_closed notn) ] else [])
          @ if bar_ok then [ (Op "|", mtch_branches notn false false comma_ok) ] else []);
      term =
        Some
          (oflist
             ((if comma_ok then [ (Token.Op ",", patterns notn) ] else [])
             @ [ (Mapsto, body notn comma_ok); (DblMapsto, body notn comma_ok) ]));
    }

and body notn comma_ok =
  terms
    [
      (Op "|", Lazy (lazy (mtch_branches notn false false comma_ok))); (RBracket, Done_closed notn);
    ]

and patterns notn =
  terms
    [
      (Token.Op ",", Lazy (lazy (patterns notn)));
      (Mapsto, body notn true);
      (DblMapsto, body notn true);
    ]

let rec discriminees () =
  terms
    [
      (LBracket, mtch_branches implicit_mtch true true true); (Op ",", Lazy (lazy (discriminees ())));
    ]

type pattern = Matchpattern.t

(* For parsing matches, we use a special kind of scope that labels all the variables with integers (De Bruijn levels) in addition to possible strings.  Only the variables added while processing the match can be named or renamed, but all of them can be looked up by level, including those in the base scope outside the match. *)
module Matchscope : sig
  type 'a t

  val lookup_num : int -> 'a t -> 'a N.index option
  val num_of_index : 'a t -> 'a N.index -> int
  val ext : 'a t -> string option -> 'a N.suc t
  val last_num : 'a t -> int
  val exts : ('a, 'm, 'am) Raw.Indexed.bplus -> 'a t -> 'am t * (int, 'm) Vec.t
  val make : (string option, 'a) Bwv.t -> 'a t
  val names : 'a t -> (string option, 'a) Bwv.t
  val give_name : int -> string option -> 'a t -> 'a t
  val renameable : int -> 'a t -> bool
end = struct
  type _ t =
    | Matchscope :
        (string option, 'a) Bwv.t * ('a, 'b, 'ab) N.plus * (string option * int, 'b) Bwv.t * int
        -> 'ab t

  let rec lookup_num : type a. int -> a t -> a N.index option =
   fun i -> function
    (* At this point, the counter is the length of the base scope. *)
    | Matchscope (base, Zero, Emp, n) -> N.index_of_int (Bwv.length base) (n - 1 - i)
    | Matchscope (base, Suc ab, Snoc (scope, (_, j)), n) -> (
        if i = j then Some Top
        else
          match lookup_num i (Matchscope (base, ab, scope, n - 1)) with
          | Some k -> Some (Pop k)
          | None -> None)

  let check_duplicates : type b. (string option * int, b) Bwv.t -> string option -> unit =
   fun scope name ->
    match name with
    | Some name -> (
        match Bwv.find_opt (fun (y, _) -> y = Some name) scope with
        | Some _ -> fatal (Duplicate_pattern_variable name)
        | None -> ())
    | None -> ()

  (* Extend by a named variable *)
  let ext : type a. a t -> string option -> a N.suc t =
   fun (Matchscope (base, ab, scope, i)) name ->
    check_duplicates scope name;
    Matchscope (base, Suc ab, Snoc (scope, (name, i)), i + 1)

  let last_num : type a. a t -> int = fun (Matchscope (_, _, _, i)) -> i - 1

  (* Since the counter is the total length of the scope, the level of a variable is computed from its index by counting down from there. *)
  let num_of_index : type a. a t -> a N.index -> int =
   fun (Matchscope (_, _, _, n)) k -> n - 1 - N.int_of_index k

  (* Extend by a list of unnamed variables *)
  let rec exts : type a m am. (a, m, am) Raw.Indexed.bplus -> a t -> am t * (int, m) Vec.t =
   fun am scope ->
    match (am, scope) with
    | Zero, _ -> (scope, [])
    | Suc am, Matchscope (base, ab, scope, i) ->
        let newscope, levels = exts am (Matchscope (base, Suc ab, Snoc (scope, (None, i)), i + 1)) in
        (newscope, i :: levels)

  let make : type a. (string option, a) Bwv.t -> a t =
   fun base -> Matchscope (base, Zero, Emp, N.to_int (Bwv.length base))

  let names : type a. a t -> (string option, a) Bwv.t =
   fun (Matchscope (base, ab, scope, _)) -> Bwv.bappend ab base (Bwv.map fst scope)

  (* Whether a variable was added while processing the match and is still unnamed, so that it can be given a name. *)
  let renameable : type a. int -> a t -> bool =
   fun i (Matchscope (_, _, scope, _)) ->
    Option.is_some (Bwv.find_opt (fun (y, j) -> i = j && Option.is_none y) scope)

  (* Give a name to a previously added unnamed variable *)
  let give_name : type a. int -> string option -> a t -> a t =
   fun i x (Matchscope (base, ab, scope, n)) ->
    check_duplicates scope x;
    Matchscope
      ( base,
        ab,
        Bwv.map
          (fun (y, j) ->
            if i = j then
              match y with
              | None -> (x, j)
              | Some _ -> fatal (Anomaly "renaming already-named pattern variable")
            else (y, j))
          scope,
        n )
end

(* An ('a, 'n) branch is a scope of 'a variables, a vector of 'n patterns, and a body to be parsed in the scope extended by the variables in those patterns.  At the beginning, all the branches start out with the same scope of variables, but as we proceed they can get different ones.  All the branches in a single invocation of process_match have the same *number* of variables in scope, but different branches could have different *names* for those variables. *)
type ('a, 'n) branch =
  'a Matchscope.t
  * (pattern, 'n) Vec.t
  * [ `Normal of Asai.Range.t option | `Cube of bool ref located list ]
  * wrapped_parse

(* An ('a, 'm, 'n) cbranch is a branch, with scope of 'a variables, that starts with a constructor (unspecified) having 'm arguments and proceeds with 'n other patterns.  The arguments of the constructor, unlike the other patterns, can carry explicit boundary variables.  *)
type ('a, 'm, 'n) cbranch =
  'a Matchscope.t
  * (Matchpattern.arg, 'm) Vec.t
  * (pattern, 'n) Vec.t
  * [ `Normal of Asai.Range.t option | `Cube of bool ref located list ]
  * wrapped_parse

(* An ('a, 'n) cbranches is a Bwd of branches that start with the same constructor, which always has the same number of arguments, along with a scope of 'a variables common to those branches. *)
type (_, _) cbranches =
  | CBranches : Constr.t located * ('a, 'm, 'n) cbranch Bwd.t -> ('a, 'n) cbranches

(* A discriminee of a match that is already a variable in the match scope, identified by its level (see Matchscope), possibly with a face.  This includes the pattern variables, which become discriminees for deep matching, and also the later discriminees of a match with several of them, which we process only once (see bind_discriminees).  It is "generated" if it is a variable let-bound by the parser to a discriminee that is not a variable, so that matching against it is explicitly non-dependent.  It also remembers the window modality of the discriminee, if any, which is also the modality with which a generated variable is let-bound. *)
type disc_var = {
  num : int;
  face : string option;
  generated : bool;
  window : string located list located option;
}

let disc_var num = { num; face = None; generated = false; window = None }

let process_ix : type a. a Matchscope.t -> disc_var -> a synth located =
 fun ctx { num; face; generated = _; window = _ } ->
  match Matchscope.lookup_num num ctx with
  | Some k -> unlocated (Raw.Var (k, face))
  | None -> fatal (Anomaly "invalid parse-level in processing match")

(* A discriminee of a match, along with an optional window modality with which to lock the discriminee.  A window modality is written by ascribing the discriminee with a modality and a placeholder type, as in "match (x :m| _) [...". *)
type discriminee = {
  tm : wrapped_parse;
  window : string located list located option;
  ty : wrapped_parse option;
}

let get_discriminee_window (w : wrapped_parse) : discriminee located =
  let (Wrap tm) = w in
  let discriminee =
    match tm.value with
    | Notn ((AscVar, _), n) -> (
        match args n with
        | [
         Token (LParen, _);
         Term x;
         Token (Colon, _);
         Term modality;
         Token (Op "|", _);
         Term ty;
         Token (RParen, _);
        ] -> (
            match ty.value with
            | Placeholder _ -> { tm = Wrap x; window = Some (get_modality fst modality); ty = None }
            | _ -> { tm = Wrap x; window = Some (get_modality fst modality); ty = Some (Wrap ty) })
        | Token (LBrace, _) :: _ -> fatal (Parse_error "invalid braces")
        | _ -> { tm = w; window = None; ty = None })
    | _ -> { tm = w; window = None; ty = None } in
  locate discriminee tm.loc

let process_obs_or_ix : type a.
    a Matchscope.t ->
    (discriminee located, disc_var) Either.t ->
    a synth located * string located list located option =
 fun ctx -> function
  | Left { value = { tm = Wrap x; window; ty = None }; loc = _ } ->
      (process_synth (Matchscope.names ctx) x "discriminee of match", window)
  | Left { value = { tm = Wrap x; window; ty = Some (Wrap ty) }; loc } ->
      let ctx = Matchscope.names ctx in
      (locate (Raw.Asc (process ctx x, process ctx ty)) loc, window)
  | Right v -> (process_ix ctx v, v.window)

(* The name that a pattern gives to the variable it matches: only a variable pattern names it, while a constructor pattern (which will be matched against further) leaves it anonymous. *)
let name_of_pattern : pattern -> string option = function
  | Var name -> name.value
  | Constr _ | Tuple _ -> None

type (_, _) has_patternvars =
  | Patternvars : ('a, 'm, 'am) Raw.Indexed.Patternvars.t -> ('a, 'm) has_patternvars

let pattern_loc : pattern -> Asai.Range.t option = function
  | Var name -> name.loc
  | Constr (c, _) -> c.loc
  | Tuple comps -> comps.loc

(* Assemble the pattern variables bound by the arguments of a constructor pattern.  An argument with no explicit boundary binds a single (cube) variable, while one with an explicit boundary binds one variable for each face, the last being the top face, which is the argument pattern itself. *)
let rec patternvars_of_args : type a m. (Matchpattern.arg, m) Vec.t -> (a, m) has_patternvars =
 fun args ->
  match args with
  | [] -> Patternvars []
  | { boundary = []; pat } :: args ->
      let (Patternvars xs) = patternvars_of_args args in
      Patternvars (Cube (name_of_pattern pat) :: xs)
  | { boundary = _ :: _ as boundary; pat } :: args ->
      let (Wrap pats) = Vec.of_list (boundary @ [ pat ]) in
      let (Bplus ac) = Raw.Indexed.bplus (Vec.length pats) in
      let (Patternvars xs) = patternvars_of_args args in
      Patternvars
        (Boundary
           (Indexed.Namevec.of_vec ac
              (Vec.map (fun p -> locate_opt (pattern_loc p) (name_of_pattern p)) pats))
        :: xs)

(* The patterns to be matched against the variables bound by the arguments of a constructor pattern, in each of 'k branches for that constructor: one for each variable, i.e. a single pattern for a cube variable, and one for each face of an explicit boundary.  Thus they all have the same length, namely the number of variables bound, which is recorded by the bplus.  The shape of the variables is given by a Patternvars (computed from the first branch), and a branch whose boundaries don't match that shape is an error, since all the branches for a single constructor must extend the scope by the same number of variables. *)
type (_, _, _) flat_patterns =
  | Flat :
      ('a, 'b, 'am) Raw.Indexed.bplus * ((pattern, 'b) Vec.t, 'k) Vec.t
      -> ('a, 'am, 'k) flat_patterns

(* Prepend the patterns for the faces of one explicit boundary, given in each branch as a list of boundary patterns followed by the top one, to the flattened patterns of the remaining arguments. *)
let rec flatten_boundary : type a c ac b am k.
    (a, c, ac) Raw.Indexed.Namevec.t ->
    (pattern list * pattern, k) Vec.t ->
    (ac, b, am) Raw.Indexed.bplus ->
    ((pattern, b) Vec.t, k) Vec.t ->
    (a, am, k) flat_patterns =
 fun ns heads ab rest ->
  match ns with
  | [] -> fatal (Anomaly "empty boundary of match pattern variable")
  | [ _ ] ->
      Flat
        ( Suc ab,
          Vec.mmap
            (fun [ p; ps ] ->
              match p with
              | [], pat -> Vec.cons pat ps
              | x :: _, _ -> fatal ?loc:(pattern_loc x) Inconsistent_patterns)
            [ heads; rest ] )
  | _ :: (_ :: _ as ns) ->
      let [ fsts; snds ] =
        Vec.pmap
          (fun [ hd ] ->
            match hd with
            | [], pat -> fatal ?loc:(pattern_loc pat) Inconsistent_patterns
            | x :: bdry, pat -> [ x; (bdry, pat) ])
          [ heads ] (Cons (Cons Nil)) in
      let (Flat (ab, rest)) = flatten_boundary ns snds ab rest in
      Flat (Suc ab, Vec.mmap (fun [ p; ps ] -> Vec.cons p ps) [ fsts; rest ])

let rec flatten_args : type a m am k.
    (a, m, am) Raw.Indexed.Patternvars.t ->
    ((Matchpattern.arg, m) Vec.t, k) Vec.t ->
    (a, am, k) flat_patterns =
 fun xs argss ->
  match xs with
  | [] -> Flat (Zero, Vec.map (fun _ -> Vec.[]) argss)
  | Cube _ :: xs ->
      let [ heads; tails ] =
        Vec.pmap
          (fun [ (args : (Matchpattern.arg, m) Vec.t) ] ->
            match args with
            | { boundary = []; pat } :: tail -> [ pat; tail ]
            | { boundary = x :: _; pat = _ } :: _ ->
                fatal ?loc:(pattern_loc x) Inconsistent_patterns)
          [ argss ] (Cons (Cons Nil)) in
      let (Flat (ab, rest)) = flatten_args xs tails in
      Flat (Suc ab, Vec.mmap (fun [ p; ps ] -> Vec.cons p ps) [ heads; rest ])
  | Boundary ns :: xs ->
      let [ heads; tails ] =
        Vec.pmap
          (fun [ (args : (Matchpattern.arg, m) Vec.t) ] ->
            let (({ boundary; pat } : Matchpattern.arg) :: tail) = args in
            [ (boundary, pat); tail ])
          [ argss ] (Cons (Cons Nil)) in
      let (Flat (ab, rest)) = flatten_args xs tails in
      flatten_boundary ns heads ab rest

(* The names of the variables in scope in a branch, including those that will be given to variables already in scope when we process the remaining patterns. *)
let rec eventual_names : type a n.
    a Matchscope.t ->
    ((discriminee located, disc_var) Either.t, n) Vec.t ->
    (pattern, n) Vec.t ->
    (string option, a) Bwv.t =
 fun ctx xs pats ->
  match (xs, pats) with
  | [], [] -> Matchscope.names ctx
  | Right { num; face = None; _ } :: xs, Var y :: pats when Matchscope.renameable num ctx ->
      eventual_names (Matchscope.give_name num y.value ctx) xs pats
  | _ :: xs, _ :: pats -> eventual_names ctx xs pats

(* Given a scope of 'a variables, a vector of 'n not-yet-processed discriminees or previous match variables, and a list of branches with 'n patterns each, compile them into a nested match.  The scope given as an argument to this function is used only for the discriminees; it is the original scope extended by unnamed variables (since the discriminees can't actually depend on the pattern variables).  The scopes used for the branches, which also include pattern variables, are stored in the branch data structures. *)
let rec process_branches : type a n.
    a Matchscope.t ->
    ((discriminee located, disc_var) Either.t, n) Vec.t ->
    disc_var Bwd.t ->
    (a, n) branch list ->
    Asai.Range.t option ->
    [ `Implicit | `Explicit of wrapped_parse | `Nondep of int located option ] ->
    a check located * bool ref located list =
 fun xctx xs seen branches loc sort ->
  match branches with
  (* An empty match, having no branches, compiles to a refutation that will check by looking for any discriminee with an empty type.  This can only happen as the top-level call, so 'seen' should be empty and we really can just take all the discriminees. *)
  | [] -> (
      let tms = Vec.to_list_map (fun x -> process_obs_or_ix xctx x) xs in
      let ctx = Matchscope.names xctx in
      let explicit_or_nondep sort =
        match xs with
        | [ Left { value = { tm = Wrap tm; window; ty }; loc = tmloc } ] ->
            let tm =
              match ty with
              | None -> (
                  match process ctx tm with
                  | { value = Synth tm; loc } -> locate tm loc
                  | _ -> fatal (Nonsynthesizing "match discriminee"))
              | Some (Wrap ty) -> locate (Raw.Asc (process ctx tm, process ctx ty)) tmloc in
            ( locate
                (Synth (Match { tm; window; sort; branches = Emp; refutables = None; highers = [] }))
                loc,
              [] )
        | _ -> fatal (Anomaly "multiple match with return-type") in
      match sort with
      | `Implicit -> (locate (Refute (tms, `Implicit)) loc, [])
      | `Explicit (Wrap motive) -> explicit_or_nondep (`Explicit (process ctx motive))
      | `Nondep i -> explicit_or_nondep (`Nondep i))
  (* If there are no patterns left, and hence no discriminees either, we require that there must be exactly one branch. *)
  | (_, [], _, _) :: _ :: _ -> fatal No_remaining_patterns
  (* If that one remaining branch is a refutation, we refute all the "seen" terms or variables. *)
  | [ (_, [], _, Wrap { value = Notn ((Dot, _), _); loc }) ] ->
      let [] = xs in
      let tms = Bwd_extra.to_list_map (fun i -> process_obs_or_ix xctx (Right i)) seen in
      (locate (Refute (tms, `Explicit)) loc, [])
  (* Otherwise, the result is just the body of that branch. *)
  | [ (bodyctx, [], cube, Wrap body) ] ->
      let [] = xs in
      let cube =
        match cube with
        | `Cube bs -> bs
        | `Normal _ -> [] in
      (process (Matchscope.names bodyctx) body, cube)
  (* If the first pattern of the first branch is a variable, then the same must be true of all the other branches, but they could all have different variable names. *)
  | (xctx, Var name :: _, _, _) :: _ as branches -> (
      (* The variable is assigned to the value of the first discriminee. *)
      let (x :: xs) = xs in
      (* In general, we have to let-bind it to the discriminee term, adding it as a new variable to the scope.  A discriminee with a window modality is let-bound modally, so that it is synthesized in the context locked by the window, as it would be if it were matched against. *)
      let let_bind ?window stm =
        let branches =
          List.map
            (function
              | bodyctx, (Var y :: patterns : (pattern, n) Vec.t), cube, body ->
                  (Matchscope.ext bodyctx y.value, patterns, cube, body)
              | _, (Constr _ | Tuple _) :: _, _, _ -> fatal Overlapping_patterns)
            branches in
        Reporter.try_with
          (fun () ->
            let xctx = Matchscope.ext xctx None in
            let seen = Snoc (seen, { (disc_var (Matchscope.last_num xctx)) with window }) in
            let mtch, any_constrs = process_branches xctx xs seen branches loc sort in
            let modality = Option.value window ~default:(locate_opt None []) in
            let pattern = locate_opt name.loc (Let_var name) in
            (locate (Synth (Let { modality; tm = stm; body = mtch; pattern })) loc, any_constrs))
          ~fatal:(fun d ->
            match d.message with
            | No_remaining_patterns -> fatal ?loc:name.loc Overlapping_patterns
            | _ -> fatal_diagnostic d) in
      match x with
      | Right ({ face = None; _ } as v) when Matchscope.renameable v.num xctx ->
          (* If that discriminee is an unnamed variable that was introduced earlier, such as a pattern variable, then we just alias the current variable name to it. *)
          let branches =
            List.map
              (function
                | bodyctx, (Var y :: patterns : (pattern, n) Vec.t), cube, body ->
                    (Matchscope.give_name v.num y.value bodyctx, patterns, cube, body)
                | _, (Constr _ | Tuple _) :: _, _, _ -> fatal Overlapping_patterns)
              branches in
          let seen = Snoc (seen, v) in
          process_branches xctx xs seen branches loc sort
      | Right v -> let_bind ?window:v.window (process_ix xctx v)
      | Left { value = { window = Some window; _ }; _ } as x ->
          let_bind ~window (fst (process_obs_or_ix xctx x))
      | Left { value = { tm = Wrap tm; window = None; ty = _ }; loc = _ } ->
          let_bind (process_synth (Matchscope.names xctx) tm "discriminee of match"))
  (* If the first pattern of the first branch is a tuple, the same must be true of all the other branches, with the same labels on their components.  Like the arguments of a constructor, the components become new discriminees, which we add to the scope as unnamed variables, and the whole is compiled to a split of the discriminee into those variables. *)
  | (_, Tuple { value = comps; loc = tloc } :: _, _, _) :: _ as branches ->
      (* The labels of the components, and whether each is a pattern or a dot ".", which must be the same in all branches.  Only the patterns become discriminees. *)
      let shape comps =
        List.map
          (fun ((l : string option located), p) -> (l, if Option.is_some p then `Var else `Dot))
          comps in
      let labels = shape comps in
      let same_shape tcomps =
        List.map (fun ((l : string option located), d) -> (l.value, d)) (shape tcomps)
        = List.map (fun ((l : string option located), d) -> (l.value, d)) labels in
      (* The pattern variables are named after the components of the first branch that are variables. *)
      let (Wrap first) = Vec.of_list (List.filter_map snd comps) in
      let (Patternvars xs_names) = patternvars_of_args (Vec.map Matchpattern.explicit first) in
      let (Bplus_to ab) = Raw.Indexed.Patternvars.bplus xs_names in
      let k = Raw.Indexed.bplus_right ab in
      let brs =
        List.map
          (function
            | bodyctx, (Tuple tcomps :: patterns : (pattern, n) Vec.t), cube, body -> (
                if not (same_shape tcomps.value) then fatal ?loc:tcomps.loc Inconsistent_patterns;
                match Vec.of_list_length k (List.filter_map snd tcomps.value) with
                | Some tpats -> (bodyctx, tpats, patterns, cube, body)
                | None -> fatal ?loc:tcomps.loc Inconsistent_patterns)
            | _, Var x :: _, _, _ -> fatal ?loc:x.loc Overlapping_patterns
            | _, Constr (c, _) :: _, _, _ -> fatal ?loc:c.loc Inconsistent_patterns)
          branches in
      let (Plus bn) = Fwn.plus (Raw.Indexed.bplus_right ab) in
      let newxctx, newnums = Matchscope.exts ab xctx in
      let (x :: xs) = xs in
      let newxs = Vec.append bn (Vec.map (fun n -> Either.Right (disc_var n)) newnums) xs in
      let newbrs =
        List.map
          (fun (bodyctx, tpats, pats, cube, body) ->
            (fst (Matchscope.exts ab bodyctx), Vec.append bn tpats pats, cube, body))
          brs in
      let rest, highers =
        Reporter.try_with ~fatal:(fun d ->
            match d.message with
            | No_remaining_patterns -> fatal ?loc:tloc Overlapping_patterns
            | _ -> fatal_diagnostic d)
        @@ fun () -> process_branches newxctx newxs seen newbrs loc `Implicit in
      let tm, window = process_obs_or_ix xctx x in
      let sort =
        match (x, sort) with
        | Right { generated = true; _ }, `Implicit -> `Nondep
        | _, `Implicit -> `Implicit
        | _, `Nondep _ -> `Nondep
        | _, `Explicit (Wrap motive) -> `Explicit (process (Matchscope.names xctx) motive) in
      ( locate
          (Synth
             (Split
                {
                  tm;
                  window;
                  labels;
                  xs = locate_opt tloc xs_names;
                  body = rest;
                  sort;
                  highers = [];
                }))
          loc,
        highers )
  (* If the first pattern of the first branch is a constructor, the same must be true of all the other branches, and we can sort them by constructor.  We require that each constructor always appear with the same number of arguments. *)
  | (xctx, Constr _ :: _, _, _) :: _ as branches ->
      let cbranches =
        List.fold_left
          (fun acc branch ->
            match branch with
            | bodyctx, (Constr (c, pats) :: patterns : (pattern, n) Vec.t), cube, body ->
                acc
                |> Abwd.update c.value (function
                  | None | Some (CBranches (_, Emp)) ->
                      Some (CBranches (c, Snoc (Emp, (bodyctx, pats, patterns, cube, body))))
                  | Some (CBranches (c', (Snoc (_, (_, pats', _, _, _)) as cbrs))) -> (
                      match Fwn.compare (Vec.length pats) (Vec.length pats') with
                      | Neq -> fatal Inconsistent_patterns
                      | Eq ->
                          Some (CBranches (c', Snoc (cbrs, (bodyctx, pats, patterns, cube, body))))))
            | _, Var x :: _, _, _ -> fatal ?loc:x.loc Overlapping_patterns
            | _, Tuple comps :: _, _, _ -> fatal ?loc:comps.loc Inconsistent_patterns)
          Abwd.empty branches in
      let (x :: xs) = xs in
      let [ branches; highers ] =
        (* Now we recursively process each of those families of branches. *)
        Mbwd.pmap
          (fun [ (x, CBranches (type m) ((c, brs) : _ * (_, m, _) cbranch Bwd.t)) ] ->
            match Bwd.to_list brs with
            | [] -> fatal (Anomaly "empty list of branches for constructor")
            | (_, pats, _, _, _) :: _ as brs ->
                (* The abstraction symbols of all these branches have to be checked against the dimension of the discriminee. *)
                let cubes = List.map (fun (_, _, _, cube, _) -> cube) brs in
                (* The pattern variables of this constructor, for all of its direct arguments, including explicit boundaries if any (grouped with their primary argument).  This doesn't incorporate yet which of these arguments may be further deep patterns, those are just marked here as unnamed.  The names, if any, are taken from the first branch for this constructor; the other branches must bind the same number of variables with the same explicitness of boundaries, but can name them differently in their own scopes.  Every variable, including each face of an explicit boundary, is a new discriminee to be matched against the corresponding pattern; so like an ordinary discriminee it is added to the scope anonymously, and named by process_branches if its pattern is a variable. *)
                let (Patternvars names) = patternvars_of_args pats in
                let (Wrap brs) = Vec.of_list brs in
                (* Now we pass through all the branches and flatten their patterns into a list of patterns, one for each pattern variable, with explicit boundaries interspersed with primary arguments.  Which of them are primary or boundaries is remembered by "names". *)
                let (Flat (ab, newpats)) =
                  flatten_args names (Vec.map (fun (_, cpats, _, _, _) -> cpats) brs) in
                let (Plus bn) = Fwn.plus (Raw.Indexed.bplus_right ab) in
                (* We add all the variables to the ambient scope (the one used for the discriminees) as unnamed.  This is fine because none of the names bound by the patterns are visible to the discriminees. *)
                let newxctx, newnums = Matchscope.exts ab xctx in
                let newxs =
                  Vec.append bn (Vec.map (fun n -> Either.Right (disc_var n)) newnums) xs in
                (* Now we add all those patterns and variables to each branch.  These are also added as unnamed for now although they may have names in each branch; we add those names with [give_name] when we encounter them as patterns in the [Var] case above. *)
                let newbrs =
                  Vec.mmap
                    (fun [ (bodyctx, _, pats, cube, body); fpats ] ->
                      (fst (Matchscope.exts ab bodyctx), Vec.append bn fpats pats, cube, body))
                    [ brs; newpats ]
                  |> Vec.to_list in
                Reporter.try_with ~fatal:(fun d ->
                    match d.message with
                    | No_remaining_patterns ->
                        fatal ?loc:c.loc (Duplicate_constructor_in_match c.value)
                    | _ -> fatal_diagnostic d)
                @@ fun () ->
                (* Now we recurse, looking for the next pattern.  After the first outer match, we always switch to implicit matches. *)
                let rest, bs = process_branches newxctx newxs seen newbrs loc `Implicit in
                (* Errors about the constructor of these branches as a whole, such as having the wrong number of arguments, are located at its first occurrence. *)
                (* If this is the only branch for this constructor, but there are others for other constructors, then the variables bound earlier might have been named by one of those, so we record the names given by this one.  If there are several branches for this constructor, they will be separated by some later match. *)
                let scope =
                  match (newbrs, branches) with
                  | [ (bodyctx, pats, _, _) ], _ :: _ :: _ ->
                      Some (eventual_names bodyctx newxs pats)
                  | _ -> None in
                Hlist.Hlist.cons (x, Raw.Branch (locate names c.loc, cubes, scope, rest)) [ bs ])
          [ cbranches ] (Cons (Cons Nil)) in
      let tm, window = process_obs_or_ix xctx x in
      let refutables =
        Some
          {
            refutables =
              (fun plus_args ->
                let xctx, _ = Matchscope.exts plus_args xctx in
                Bwd_extra.prepend_map
                  (fun v -> process_obs_or_ix xctx (Right v))
                  seen
                  (Vec.to_list_map (process_obs_or_ix xctx) xs));
          } in
      let sort =
        match (x, sort) with
        (* A match against a variable let-bound by the parser to a discriminee that is not a variable can't refine anything, so we make it explicitly non-dependent, to silence the hint about falling back from a dependent match. *)
        | Right { generated = true; _ }, `Implicit -> `Nondep None
        | _, `Implicit -> `Implicit
        | _, `Nondep i -> `Nondep i
        | _, `Explicit (Wrap motive) -> `Explicit (process (Matchscope.names xctx) motive) in
      ( locate (Synth (Match { tm; window; sort; branches; refutables; highers = [] })) loc,
        List.flatten (Bwd.to_list highers) )

(* In a match with several discriminees, the later ones are matched against in every branch of the matches against the earlier ones.  Rather than processing them separately in each branch, we process each of them once, in the scope outside the whole match (which is the only scope they can refer to anyway).  A discriminee that is a variable (possibly with a face) is then referred to by its level in every branch, so that matching against it can still refine it.  Any other discriminee is let-bound outside the whole match to a new unnamed variable, so that it is also typechecked only once, in the context outside the match, which is where it makes sense; matching against that variable is non-dependent, as matching against a term would be anyway.  A discriminee with a window modality is treated likewise, except that if it is not a variable it is let-bound modally with that window, so that it is synthesized in the context locked by the window; either way the variable remembers the window, to match against it with.  We return the scope extended by the let-bound variables, the processed discriminees, the branches with their scopes extended likewise, and a function that wraps the let-bindings around the match. *)
type (_, _, _) bound_discriminees =
  | Bound :
      'b Matchscope.t
      * ((discriminee located, disc_var) Either.t, 'n) Vec.t
      * ('b, 'm) branch list
      * ('b check located -> 'a check located)
      -> ('a, 'n, 'm) bound_discriminees

let rec bind_discriminees : type a n m.
    a Matchscope.t ->
    ((discriminee located, disc_var) Either.t, n) Vec.t ->
    (a, m) branch list ->
    (a, n, m) bound_discriminees =
 fun xctx xs branches ->
  match xs with
  | [] -> Bound (xctx, [], branches, Fun.id)
  | (Left _ as x) :: xs -> (
      let stm, window = process_obs_or_ix xctx x in
      match stm.value with
      | Var (k, face) ->
          let v =
            Either.Right { num = Matchscope.num_of_index xctx k; face; generated = false; window }
          in
          let (Bound (xctx, xs, branches, wrap)) = bind_discriminees xctx xs branches in
          Bound (xctx, v :: xs, branches, wrap)
      | _ ->
          let xctx = Matchscope.ext xctx None in
          let v =
            Either.Right { num = Matchscope.last_num xctx; face = None; generated = true; window }
          in
          let branches =
            List.map
              (fun (bodyctx, pats, cube, body) -> (Matchscope.ext bodyctx None, pats, cube, body))
              branches in
          let (Bound (xctx, xs, branches, wrap)) = bind_discriminees xctx xs branches in
          Bound
            ( xctx,
              v :: xs,
              branches,
              fun tm ->
                let tm = wrap tm in
                let modality = Option.value window ~default:(locate_opt None []) in
                let pattern = locate_opt None (Let_var (locate_opt None None)) in
                locate (Synth (Let { modality; tm = stm; body = tm; pattern })) tm.loc ))
  | (Right _ as x) :: xs ->
      let (Bound (xctx, xs, branches, wrap)) = bind_discriminees xctx xs branches in
      Bound (xctx, x :: xs, branches, wrap)

let rec get_discriminees :
    observation list -> (discriminee located, disc_var) Either.t Vec.wrapped * observation list =
 fun obs ->
  match obs with
  | Term tm :: Token (Op ",", _) :: obs ->
      let Wrap xs, obs = get_discriminees obs in
      (Wrap (Left (get_discriminee_window (Wrap tm)) :: xs), obs)
  | Term tm :: obs -> (Wrap [ Left (get_discriminee_window (Wrap tm)) ], obs)
  | _ -> invalid "match"

let rec get_patterns : type n.
    n Fwn.t ->
    observation list ->
    (pattern, n) Vec.t
    * [ `Normal of Asai.Range.t option | `Cube of bool ref located list ]
    * observation list =
 fun n obs ->
  match (n, obs) with
  | _, [] | Zero, _ -> invalid "match"
  | Suc Zero, Term tm :: Token (Mapsto, (_, loc)) :: obs ->
      ([ Postprocess.get_pattern tm ], `Normal loc, obs)
  | Suc Zero, Term tm :: Token (DblMapsto, (_, loc)) :: obs ->
      ([ Postprocess.get_pattern tm ], `Cube [ locate (ref false) loc ], obs)
  | Suc Zero, Term _ :: Term tm :: _ ->
      fatal ?loc:tm.loc (Parse_error "too many match pattern variables")
  | Suc Zero, Term tm :: _ -> fatal ?loc:tm.loc (Parse_error "invalid match pattern")
  | Suc (Suc _ as n), Term tm :: Token (Op ",", _) :: obs ->
      let pats, cube, obs = get_patterns n obs in
      (Postprocess.get_pattern tm :: pats, cube, obs)
  | Suc (Suc _), Term tm :: _ -> fatal ?loc:tm.loc Wrong_number_of_patterns
  | _ -> invalid "match"

let rec get_branches : type a n. a Matchscope.t -> n Fwn.t -> observation list -> (a, n) branch list
    =
 fun ctx n obs ->
  match obs with
  | [ Token (RBracket, _) ] -> []
  | Token (Op "|", _) :: obs -> (
      let pats, cube, obs = get_patterns n obs in
      match obs with
      | Term body :: obs ->
          let branches = get_branches ctx n obs in
          (ctx, pats, cube, Wrap body) :: branches
      | _ -> invalid "match")
  | _ -> invalid "match"

(* A version of get_patterns that doesn't require a specific number of patterns in advance. *)
let rec get_any_patterns :
    observation list ->
    pattern Vec.wrapped
    * [ `Normal of Asai.Range.t option | `Cube of bool ref located list ]
    * observation list =
 fun obs ->
  match obs with
  | Term tm :: Token (Mapsto, (_, loc)) :: obs ->
      (Wrap [ Postprocess.get_pattern tm ], `Normal loc, obs)
  | Term tm :: Token (DblMapsto, (_, loc)) :: obs ->
      (Wrap [ Postprocess.get_pattern tm ], `Cube [ locate (ref false) loc ], obs)
  | Term tm :: Token (Op ",", _) :: obs ->
      let Wrap pats, cube, obs = get_any_patterns obs in
      (Wrap (Postprocess.get_pattern tm :: pats), cube, obs)
  | _ -> invalid "match"

let rec pp_patterns accum obs =
  match obs with
  (* Not-last pattern *)
  | Term pat :: Token (Op ",", (wscomma, _)) :: obs ->
      let ppat, wpat = pp_term pat in
      pp_patterns
        (accum ^^ ppat ^^ pp_ws `None wpat ^^ Token.pp (Op ",") ^^ pp_ws `Break wscomma)
        obs
  (* Last pattern *)
  | Term pat :: obs ->
      let ppat, wpat = pp_term pat in
      (accum ^^ ppat, wpat, obs)
  | _ -> invalid "(co)match 1"

let rec pp_branches first triv accum prews obs : document * Whitespace.t list =
  match obs with
  | [ Token (RBracket, (wsrbrack, _)) ] ->
      ( accum
        ^^ ifflat (optional (pp_ws `Nobreak) prews) (optional (pp_ws `None) prews)
        ^^ Token.pp RBracket,
        wsrbrack )
  | Token (Op "|", (wsbar, _)) :: obs -> (
      let ppats, wpats, obs = pp_patterns empty obs in
      match obs with
      | Token (mapsto, (wsmapsto, _)) :: Term body :: obs ->
          (* Comments after the arrow end with a newline of their own, so the body mustn't add another. *)
          let ibody, pbody, wbody = pp_case (`Nontrivial wsmapsto) body in
          pp_branches false triv
            (accum
            ^^ optional (pp_ws `Break) prews
               (* Don't print the starting bar if we're in flat mode. *)
            ^^ ifflat
                 (group
                    (nest 2
                       ((if first then pp_ws `None wsbar
                         else Token.pp (Op "|") ^^ pp_ws `Nobreak wsbar)
                       ^^ group (align ppats)
                       ^^ pp_ws `Nobreak wpats
                       ^^ Token.pp mapsto
                       ^^ pp_ws `Break wsmapsto
                       ^^ ibody)))
                 (group
                    (nest 2
                       ((if first && triv = `Trivial then pp_ws `None wsbar
                         else Token.pp (Op "|") ^^ pp_ws `Nobreak wsbar)
                       ^^ group (align ppats)
                       ^^ pp_ws `Nobreak wpats
                       ^^ Token.pp mapsto
                       ^^ pp_ws `Break wsmapsto
                       ^^ ibody)))
            ^^ nest 2 pbody)
            (Some wbody) obs
      | _ -> invalid "(co)match 2")
  | _ -> invalid "(co)match 3"

let rec pp_discriminees accum prews obs : document * Whitespace.t list * observation list =
  match obs with
  (* Not-last discriminee *)
  | Term x :: Token (Op ",", (wscomma, _)) :: obs ->
      let px, wx = pp_term x in
      pp_discriminees
        (accum ^^ pp_ws `Break prews ^^ px ^^ pp_ws `None wx ^^ Token.pp (Op ","))
        wscomma obs
  (* Last discriminee *)
  | Term x :: (Token (Return, _) :: _ as obs) ->
      let px, wx = pp_term x in
      (accum ^^ pp_ws `Break prews ^^ px, wx, obs)
  | Term x :: (Token (LBracket, _) :: _ as obs) ->
      let px, wx = pp_term x in
      (accum ^^ pp_ws `Break prews ^^ px, wx, obs)
  | _ -> invalid "(co)match 4"

(* Print an implicit match, explicit match, matching lambda, or comatch, with possible multiple discriminees and possible 'return'.  We can combine comatches with matches because a "field" is just a term that can be printed like a pattern.  Always nontrivial. *)
let pp_match triv = function
  | Token (Match, (wsmatch, _)) :: obs -> (
      let pmatch, wsmatch, obs = pp_attributes (Token.pp Match) wsmatch obs in
      let pdisc, wdisc, obs = pp_discriminees pmatch wsmatch obs in
      let pret, wret, obs =
        match obs with
        (* The motive is parsed as an abstraction sub-notation *)
        | Token (Return, (wsreturn, _)) :: Term motive :: Token (LBracket, (wslbrack, _)) :: obs ->
            let pmotive, wmotive = pp_term motive in
            (* The "return" clause stays on the line of the "match" if it fits there, and otherwise moves to the next line, indented further than the branches. *)
            ( group
                (nest 4
                   (pp_ws `Break wdisc
                   ^^ Token.pp Return
                   ^^ pp_ws `Nobreak wsreturn
                   ^^ pmotive
                   ^^ pp_ws `Nobreak wmotive
                   ^^ Token.pp LBracket)),
              wslbrack,
              obs )
        | Token (LBracket, (wslbrack, _)) :: obs ->
            (pp_ws `Nobreak wdisc ^^ Token.pp LBracket, wslbrack, obs)
        | _ -> invalid "(co)match 5" in
      match obs with
      | [ Token (RBracket, (wsrbrack, _)) ] ->
          (* The empty match fits all on one line *)
          ( align (group (hang 2 pdisc) ^^ pret ^^ pp_ws `Nobreak wret ^^ Token.pp RBracket),
            empty,
            wsrbrack )
      | _ ->
          let pbranches, wbranches =
            pp_branches true `Nontrivial empty None (must_start_with (Op "|") obs) in
          (align (group (hang 2 pdisc) ^^ pret), group (pp_ws `Break wret ^^ pbranches), wbranches))
  | Token (LBracket, (wslbrack, _)) :: obs ->
      let plbrack, wslbrack, obs = pp_attributes (Token.pp LBracket) wslbrack obs in
      let pbranches, wbranches = pp_branches true triv empty None (must_start_with (Op "|") obs) in
      ( plbrack,
        group (pp_ws (if triv = `Trivial then `Nobreak else `Break) wslbrack ^^ pbranches),
        wbranches )
  | _ -> invalid "(co)match 6"

(* The ⤇ toggles returned by process_branches belong to the outermost match or split it produced, which may lie under let-bindings of variable patterns.  If there is none, nothing was matched, so a ⤇ was an abstraction over a zero-dimensional "match". *)
let rec attach_highers : type a. a check located -> bool ref located list -> a check located =
 fun mtch highers ->
  match (mtch.value, highers) with
  | Synth (Match data), _ -> locate_opt mtch.loc (Synth (Match { data with highers }))
  | Synth (Split data), _ -> locate_opt mtch.loc (Synth (Split { data with highers }))
  | Synth (Let data), _ :: _ ->
      locate_opt mtch.loc (Synth (Let { data with body = attach_highers data.body highers }))
  | _, [] -> mtch
  | _, b :: _ -> fatal ?loc:b.loc (Zero_dimensional_cube_abstraction "match")

let () =
  (* Implicit matches can be multiple and deep matches, with multiple discriminees and multiple patterns. *)
  make implicit_mtch
    {
      name = "implicit match";
      tree = Closed_entry (eop Match (with_attributes (discriminees ())));
      processor =
        (fun ctx obs loc ->
          let ctx = Matchscope.make ctx in
          match strip_gen_attributes obs with
          | Token (Match, _) :: obs -> (
              let Wrap xs, obs = get_discriminees obs in
              let branches =
                match obs with
                | [ Token (LBracket, _); Token (RBracket, _) ] -> []
                | Token (LBracket, _) :: obs ->
                    get_branches ctx (Vec.length xs) (must_start_with (Op "|") obs)
                | _ -> invalid "implicit_match" in
              (* The first discriminee is matched against only once, but the later ones we process once outside the whole match. *)
              match xs with
              | [] -> invalid "implicit_match"
              | x :: xs ->
                  let (Bound (ctx, xs, branches, wrap)) = bind_discriminees ctx xs branches in
                  let mtch, highers = process_branches ctx (x :: xs) Emp branches loc `Implicit in
                  wrap (attach_highers mtch highers))
          | _ -> invalid "implicit_match");
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "match"));
      print_term = None;
      print_case = Some pp_match;
      is_case = (fun _ -> true);
    };
  (* Explicitly typed matches can be deep, but not (yet) multiple. *)
  make explicit_mtch
    {
      name = "explicit match";
      tree =
        Closed_entry
          (eop Match
             (with_attributes
                (Inner
                   {
                     empty_branch with
                     term =
                       Some
                         (singleton Return
                            (* The motive is parsed as an abstraction sub-notation *)
                            (term LBracket (mtch_branches explicit_mtch true true false)));
                   })));
      processor =
        (fun ctx obs loc ->
          let ctx = Matchscope.make ctx in
          (* Process the branches of a match with a return-type. *)
          let with_return tm sort obs =
            let branches =
              match obs with
              | [ Token (RBracket, _) ] -> []
              | _ -> get_branches ctx Fwn.one (must_start_with (Op "|") obs) in
            let mtch, highers =
              process_branches ctx [ Left (get_discriminee_window (Wrap tm)) ] Emp branches loc sort
            in
            attach_highers mtch highers in
          match strip_gen_attributes obs with
          | Token (Match, _)
            :: Term tm
            :: Token (Return, _) (* The motive is parsed as an abstraction sub-notation *)
            :: Term ({ value = Notn ((Abs, _), n); _ } as motive)
            :: Token (LBracket, _)
            :: obs ->
              let sort =
                match args n with
                | [ Term vars; Token (Mapsto, _); Term { value = Placeholder _; _ } ] ->
                    (* TODO: Should not be ascribed, and especially not modal *)
                    let (Extctx (mn, _, _, _)) = get_vars (Matchscope.names ctx) vars in
                    `Nondep
                      (Some ({ value = N.to_int (N.plus_right mn); loc = vars.loc } : int located))
                | _ -> `Explicit (Wrap motive) in
              with_return tm sort obs
          (* A bare placeholder as the motive also indicates a non-dependent match, without having to give the right number of variables for the indices. *)
          | Token (Match, _)
            :: Term tm
            :: Token (Return, _)
            :: Term { value = Placeholder _; _ }
            :: Token (LBracket, _)
            :: obs -> with_return tm (`Nondep None) obs
          | Token (Match, _) :: _ :: Token (Return, _) :: Term nonabs :: Token (LBracket, _) :: _ ->
              fatal ?loc:nonabs.loc (Parse_error "match motive is not an abstraction")
          | _ -> invalid "match");
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "match"));
      print_term = None;
      print_case = Some pp_match;
      is_case = (fun _ -> true);
    };
  (* Empty matches [ ] are not allowed for mtchlam, because they are parsed separately as empty_co_match. *)
  make mtchlam
    {
      name = "matchlam";
      tree = Closed_entry (eop LBracket (with_attributes (mtch_branches mtchlam true false true)));
      processor =
        (fun ctx obs loc ->
          (* Empty matching lambdas are a different notation, empty_co_match, so here there must be at least one branch. *)
          match strip_gen_attributes obs with
          | Token (LBracket, _) :: Token (Op "|", _) :: obs | Token (LBracket, _) :: obs -> (
              (* We get the *number* of patterns from the first branch. *)
              let Wrap pats, cube, obs = get_any_patterns obs in
              match obs with
              | Term body :: obs ->
                  let n = Vec.length pats in
                  let (Bplus an) = Raw.Indexed.bplus n in
                  let ctx, xs = Matchscope.exts an (Matchscope.make ctx) in
                  let branches = get_branches ctx n obs in
                  (* If the branches consist only of variable patterns, there is no inner match to notice that they overlap. *)
                  let mtch, highers =
                    Reporter.try_with ~fatal:(fun d ->
                        match d.message with
                        | No_remaining_patterns ->
                            let loc = Vec.fold_left (fun _ pat -> pattern_loc pat) None pats in
                            fatal ?loc Overlapping_patterns
                        | _ -> fatal_diagnostic d)
                    @@ fun () ->
                    process_branches ctx
                      (Vec.mmap (fun [ i ] -> Either.Right (disc_var i)) [ xs ])
                      Emp
                      ((ctx, pats, cube, Wrap body) :: branches)
                      loc `Implicit in
                  let mtch = attach_highers mtch highers in
                  (* NB: Raw.lams produces only explicit lambdas.  Pattern-matching lambdas can't be used for implicit ones. *)
                  Raw.lams an (Vec.init (fun () -> (unlocated None, ())) n ()) mtch loc
              | _ -> invalid "match")
          | _ -> invalid "match");
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "matching abstraction"));
      print_term = None;
      print_case = Some pp_match;
      is_case = (fun _ -> true);
    }

(* ********************
   Comatches
   ******************** *)

type (_, _, _) identity += Comatch : (closed, No.plus_omega, closed) identity

let comatch : (closed, No.plus_omega, closed) notation = (Comatch, Outfix)

let rec comatch_fields () =
  let rest = terms [ (Op "|", Lazy (lazy (comatch_fields ()))); (RBracket, Done_closed comatch) ] in
  field (ops [ (Mapsto, rest); (DblMapsto, rest) ])

let rec process_comatch : type n.
    ((string * string list) option located * [ `Normal | `Cube ] located * n check option located)
    Bwd.t ->
    (string option, n) Bwv.t ->
    observation list ->
    Asai.Range.t option ->
    n check located =
 fun flds ctx obs loc ->
  match obs with
  | [ Token (RBracket, _) ] -> { value = Raw.Struct (Noeta, flds); loc }
  | Token (Op "|", _)
    :: Term { value = Field (fld, pbij, _); loc = fldloc }
    :: Token (mapsto, (_, mloc))
    :: Term tm
    :: obs ->
      let tm = process_component ctx tm in
      let cube =
        match mapsto with
        | Mapsto -> locate `Normal mloc
        | DblMapsto -> locate `Cube mloc
        | _ -> invalid "comatch" in
      (* Comatches can't have unlabeled fields.  Duplicate methods are reported when typechecking, so that other errors can be reported too. *)
      process_comatch (Snoc (flds, (locate_opt fldloc (Some (fld, pbij)), cube, tm))) ctx obs loc
  | _ -> invalid "comatch"

let () =
  make comatch
    {
      name = "comatch";
      tree =
        Closed_entry
          (eop LBracket
             (with_attributes
                (Inner
                   {
                     empty_branch with
                     ops = singleton (Op "|") (comatch_fields ());
                     field =
                       (let rest =
                          terms
                            [
                              (Op "|", Lazy (lazy (comatch_fields ())));
                              (RBracket, Done_closed comatch);
                            ] in
                        Some (ops [ (Mapsto, rest); (DblMapsto, rest) ]));
                   })));
      processor =
        (fun ctx obs loc ->
          match strip_gen_attributes obs with
          (* We strip off the starting bracket and make sure there is an initial bar, so that process_comatch can treat each clause uniformly. *)
          | Token (LBracket, _) :: obs ->
              let obs = must_start_with (Op "|") obs in
              process_comatch Emp ctx obs loc
          | _ -> invalid "comatch");
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "comatch"));
      print_term = None;
      print_case = Some pp_match;
      is_case = (fun _ -> true);
    }

(* ********************
   Empty (co)match
 ******************** *)

type (_, _, _) identity += Empty_co_match : (closed, No.plus_omega, closed) identity

let empty_co_match : (closed, No.plus_omega, closed) notation = (Empty_co_match, Outfix)

let () =
  make empty_co_match
    {
      name = "empty_co_match";
      tree =
        Closed_entry (eop LBracket (with_attributes (op RBracket (Done_closed empty_co_match))));
      processor =
        (fun _ obs loc ->
          let _ = strip_gen_attributes obs in
          { value = Empty_co_match; loc });
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "empty (co)match"));
      print_term = None;
      print_case =
        Some
          (fun _triv -> function
            | Token (LBracket, (wslbrack, _)) :: obs -> (
                let plbrack, wslbrack, obs = pp_attributes (Token.pp LBracket) wslbrack obs in
                match obs with
                | [ Token (RBracket, (wsrbrack, _)) ] ->
                    (plbrack ^^ pp_ws `Nobreak wslbrack ^^ Token.pp RBracket, empty, wsrbrack)
                | _ -> invalid "empty_co_match")
            | _ -> invalid "empty_co_match");
      is_case = (fun _ -> true);
    }

(* ********************
   Codatatypes
   ******************** *)

type (_, _, _) identity += Codata : (closed, No.plus_omega, closed) identity

let codata : (closed, No.plus_omega, closed) notation = (Codata, Outfix)

let rec codata_fields bar_ok =
  Inner
    {
      empty_branch with
      ops =
        (if bar_ok then
           oflist [ (Op "|", Lazy (lazy (codata_fields false))); (RBracket, Done_closed codata) ]
         else TokMap.empty);
      term =
        Some
          (singleton Colon
             (terms [ (Op "|", Lazy (lazy (codata_fields false))); (RBracket, Done_closed codata) ]));
    }

(* Require an attribute value to be a valid local variable name. *)
let var_of_attribute_value : wrapped_parse -> string =
 fun (Wrap x) ->
  match x.value with
  | Ident ([ s ], _) when Lexer.valid_var s -> s
  | Ident (xs, _) -> fatal ?loc:x.loc (Invalid_variable xs)
  | Placeholder _ -> fatal ?loc:x.loc (Invalid_variable [ "_" ])
  | _ -> fatal ?loc:x.loc Unrecognized_attribute

(* Construct the variable-name hints specified by a "variables" attribute value list and its mode (≔ replaces the global defaults, ⩲ prepends to them). *)
let hints_of_attribute (vals : wrapped_parse list) (mode : [ `Replace | `Prepend ]) :
    Variables.hints =
  { names = List.map var_of_attribute_value vals; fallback = mode = `Prepend }

(* Interpret the attributes of a datatype or codatatype declaration, which currently can only be "variables", giving a list of variable-name hints. *)
let process_data_attributes :
    (string list * (wrapped_parse list * [ `Replace | `Prepend ]) option * Asai.Range.t option) list ->
    Variables.hints =
 fun attrs ->
  List.fold_left
    (fun hints (strs, vals, loc) ->
      match (strs, vals) with
      | [ "variables" ], Some (vals, mode) -> hints_of_attribute vals mode
      | _ ->
          if process_gen_attribute strs vals loc then hints else fatal ?loc Unrecognized_attribute)
    Variables.no_hints attrs

(* Interpret the attributes of a record type declaration: opacity attributes and "variables". *)
let process_record_attributes :
    (string list * (wrapped_parse list * [ `Replace | `Prepend ]) option * Asai.Range.t option) list ->
    opacity * Variables.hints =
 fun attrs ->
  List.fold_left
    (fun (opacity, hints) (strs, vals, loc) ->
      match (strs, vals) with
      | [ "variables" ], Some (vals, mode) -> (opacity, hints_of_attribute vals mode)
      | [ "opaque" ], None -> (`Opaque, hints)
      | [ "transparent" ], None -> (`Transparent `Labeled, hints)
      | [ "translucent" ], None -> (`Translucent `Labeled, hints)
      | [ "transparent"; "labeled" ], None -> (`Transparent `Labeled, hints)
      | [ "transparent"; "positional" ], None -> (`Transparent `Unlabeled, hints)
      | [ "translucent"; "labeled" ], None -> (`Translucent `Labeled, hints)
      | [ "translucent"; "positional" ], None -> (`Translucent `Unlabeled, hints)
      | _ ->
          if process_gen_attribute strs vals loc then (opacity, hints)
          else fatal ?loc Unrecognized_attribute)
    (`Opaque, Variables.no_hints) attrs

(* Print the keyword introducing a "case" notation ("sig", "codata", or "data"), which begins its observation list.  Returns the printed keyword, the whitespace pending after it, and the remaining observations, or None if the observations don't start with that keyword.

   The keyword can carry a superscripted dimension, which the unparser emits to display a canonical type read back from a value of positive evaluation dimension, as "data⁽ᵉ⁾ [ … ]".  That is display-only syntax: the notation trees mark these keywords `Noss, so parsing a superscript there is a parse error, and hence a superscripted observation can only have come from the unparser. *)
let pp_case_keyword (tok : Token.t) (obs : observation list) :
    (document * Whitespace.t list * observation list) option =
  match obs with
  | Token (tok', (ws, _)) :: obs when tok' = tok -> Some (Token.pp tok, ws, obs)
  | Ss_token ((tok', (ws, _)), sups) :: obs when tok' = tok -> (
      match sups with
      | [] -> Some (Token.pp tok, ws, obs)
      | [ (dim, wsdim) ] ->
          Some
            ( Token.pp tok
              ^^ pp_ws (if Display.chars () = `Unicode then `None else `Nobreak) ws
              ^^ pp_superscript dim,
              wsdim,
              obs )
      | _ -> None)
  | _ -> None

let process_codata_field : type n lt ls rt rs lt' ls' rt' rs'.
    (string option, n) Bwv.t ->
    (lt, ls, rt, rs) parse located ->
    (lt', ls', rt', rs') parse located ->
    Field.wrapped located * n Raw.codatafield =
 fun ctx tm ty ->
  (* The self variable can be a bare identifier or placeholder, or (for a modal field) a modal ascription "(x :f| _)" specifying the locking modality f. *)
  let self_var_of : type lt ls rt rs.
      (lt, ls, rt, rs) parse located ->
      string option * string located list located option * wrapped_parse option =
   fun { value = x; loc = xloc } ->
    match x with
    | Ident ([ x ], _) when Lexer.valid_var x -> (Some x, None, None)
    | Placeholder _ -> (None, None, None)
    | Notn ((AscVar, _), n) ->
        let Wrap v, modality, Wrap ty = Postprocess.args_of_ascvar ?loc:xloc (args n) in
        let x =
          match v with
          | { value = Ident ([ x ], _); _ } when Lexer.valid_var x -> Some x
          | { value = Placeholder _; _ } -> None
          | _ -> fatal ?loc:xloc (Parse_error "invalid modal self-variable") in
        let ty =
          match ty with
          | { value = Placeholder _; _ } -> None
          | _ -> Some (Wrap ty) in
        (x, Some modality, ty)
    | Ident (x, _) -> fatal ?loc:xloc (Invalid_variable x)
    | _ -> fatal ?loc:xloc (Parse_error "invalid self-variable") in
  match tm.value with
  | App { fn; arg = { value = Field (fstr, fdstr, _); loc = fldloc }; _ } -> (
      with_loc tm.loc @@ fun () ->
      if not (Lexer.valid_field fstr) then fatal ?loc:fldloc (Invalid_field fstr);
      let x, lock, self_ty = self_var_of fn in
      match dim_of_string (String.concat "" fdstr) with
      | Some (Any fdim) ->
          let fld = Field.intern fstr fdim in
          (* Different fields can't share a name, but that is reported when typechecking, so that other errors can be reported too. *)
          let self_ty = Option.map (fun (Wrap t) -> (process ctx) t) self_ty in
          let ty = process (Bwv.snoc ctx x) ty in
          (locate_opt fldloc (Field.Wrap fld), Raw.Codatafield (x, lock, self_ty, ty))
      | None -> fatal (Invalid_field (String.concat "." ("" :: fstr :: fdstr))))
  | _ -> fatal ?loc:tm.loc (Parse_error "invalid codata field")

let rec process_codata : type n.
    Variables.hints ->
    (Field.wrapped located * n Raw.codatafield) Bwd.t ->
    (string option, n) Bwv.t ->
    observation list ->
    Asai.Range.t option ->
    n check located =
 fun hints flds ctx obs loc ->
  match obs with
  | [ Token (RBracket, _) ] -> { value = Raw.Codata (flds, hints); loc }
  | Token (Op "|", _) :: Term tm :: Token (Colon, _) :: Term ty :: obs ->
      process_codata hints (Snoc (flds, process_codata_field ctx tm ty)) ctx obs loc
  | _ -> invalid "codata 1"

let rec pp_codata_fields first prews accum obs : document * Whitespace.t list =
  match obs with
  | [ Token (RBracket, (wsrbrack, _)) ] ->
      (accum ^^ optional (pp_ws `Nobreak) prews ^^ Token.pp RBracket, wsrbrack)
  | Token (Op "|", (wsbar, _)) :: Term varfld :: Token (Colon, (wscolon, _)) :: Term body :: obs ->
      let pvarfld, wsvarfld = pp_term varfld in
      let pbody, wbody = pp_term body in
      pp_codata_fields false (Some wbody)
        (accum
        ^^ optional (pp_ws `Break) prews
        ^^ ifflat
             (group
                (nest 2
                   (* Don't start the first field with a | in flat mode. *)
                   ((if first then pp_ws `None wsbar else Token.pp (Op "|") ^^ pp_ws `Nobreak wsbar)
                   ^^ pvarfld
                   ^^ pp_ws `Break wsvarfld
                   ^^ Token.pp Colon
                   ^^ pp_ws `Nobreak wscolon
                   ^^ pbody)))
             (group
                (nest 2
                   ((Token.pp (Op "|") ^^ pp_ws `Nobreak wsbar)
                   ^^ pvarfld
                   ^^ pp_ws `Break wsvarfld
                   ^^ Token.pp Colon
                   ^^ pp_ws `Nobreak wscolon
                   ^^ pbody))))
        obs
  | _ -> invalid "codata 2"

let pp_codata _triv obs =
  match pp_case_keyword Codata obs with
  | Some (pcodata, wscodata, obs) -> (
      let withattr, wsattr, obs = pp_attributes pcodata wscodata obs in
      match obs with
      (* The empty codatatype fits all on one line *)
      | [ Token (LBracket, (wslbrack, _)); Token (RBracket, (wsrbrack, _)) ] ->
          ( withattr
            ^^ pp_ws `Nobreak wsattr
            ^^ Token.pp LBracket
            ^^ pp_ws `Nobreak wslbrack
            ^^ Token.pp RBracket,
            empty,
            wsrbrack )
      | Token (LBracket, (wslbrack, _)) :: obs ->
          let fields, ws = pp_codata_fields true None empty (must_start_with (Op "|") obs) in
          ( withattr ^^ pp_ws `Nobreak wsattr ^^ Token.pp LBracket,
            pp_ws `Break wslbrack ^^ fields,
            ws )
      | _ -> invalid "codata 3")
  | None -> invalid "codata 3"

let () =
  make codata
    {
      name = "codata";
      tree =
        Closed_entry
          (eop Codata
             (Inner
                (attributes
                   (fun () -> { empty_branch with ops = oflist [ (LBracket, codata_fields true) ] })
                   ())));
      processor =
        (fun ctx obs loc ->
          match obs with
          | Token (Codata, _) :: obs -> (
              let attrs, obs = get_attributes obs in
              let hints = process_data_attributes attrs in
              match obs with
              | [ Token (LBracket, _); Token (RBracket, _) ] ->
                  { value = Raw.Codata (Emp, hints); loc }
              | Token (LBracket, _) :: obs ->
                  process_codata hints Emp ctx (must_start_with (Op "|") obs) loc
              | _ -> invalid "codata 4")
          | _ -> invalid "codata 4");
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "codata"));
      print_term = None;
      print_case = Some pp_codata;
      is_case = (fun _ -> true);
    }

(* ********************
   Record types
   ******************** *)

type (_, _, _) identity += Record : (closed, No.plus_omega, closed) identity

let record : (closed, No.plus_omega, closed) notation = (Record, Outfix)

let rec record_fields () =
  Inner
    {
      empty_branch with
      ops = singleton RParen (Done_closed record);
      term =
        Some
          (singleton Colon
             (terms [ (Op ",", Lazy (lazy (record_fields ()))); (RParen, Done_closed record) ]));
    }

type _ any_tel = Any_tel : ('a, 'c, 'ac) Raw.tel -> 'a any_tel

(* The names of a group of record fields sharing a type, such as "fst snd" in "sig (fst snd : A)". *)
let rec record_field_names : type lt ls rt rs.
    (lt, ls, rt, rs) parse located -> string located list -> string located list option =
 fun tm accum ->
  match tm.value with
  | Ident ([ name ], _) -> Some (locate_opt tm.loc name :: accum)
  | App { fn; arg = { value = Ident ([ name ], _); loc }; _ } ->
      record_field_names fn (locate_opt loc name :: accum)
  | _ -> None

let rec process_tel : type a. (string option, a) Bwv.t -> observation list -> a any_tel =
 fun ctx obs ->
  match obs with
  | [ Token (RParen, _) ] -> Any_tel Emp
  | Token (Op ",", _) :: obs -> process_tel ctx obs
  | Term tm :: Token (Colon, _) :: Term ty :: obs -> (
      match record_field_names tm [] with
      | Some (name :: names as all_names) ->
          List.iter
            (fun ({ value = name; loc } : _ located) ->
              if not (Lexer.valid_field name) then fatal ?loc (Invalid_field name))
            all_names;
          (* The type is shared by all the fields in the group, so we process it only once, in the scope outside all of them. *)
          let ty = process ctx ty in
          let (Any_tel tel) = process_tel_same (Bwv.snoc ctx (Some name.value)) names obs in
          Any_tel (Ext (locate_map Option.some name, locate_opt None [], ty, tel))
      | _ -> fatal ?loc:tm.loc (Parse_error "invalid record field name"))
  | _ -> invalid "record"

(* The remaining fields that share the type of the previous one. *)
and process_tel_same : type a.
    (string option, a) Bwv.t -> string located list -> observation list -> a any_tel =
 fun ctx names obs ->
  match names with
  | [] -> process_tel ctx obs
  | name :: names ->
      let (Any_tel tel) = process_tel_same (Bwv.snoc ctx (Some name.value)) names obs in
      Any_tel (Same (locate_map Option.some name, tel))

let rec process_self_record : type n.
    opacity ->
    Variables.hints ->
    (Field.wrapped located * n Raw.codatafield) Bwd.t ->
    (string option, n) Bwv.t ->
    observation list ->
    Asai.Range.t option ->
    n check located =
 fun opacity hints flds ctx obs loc ->
  match obs with
  | [ Token (RParen, _) ] -> { value = Raw.SelfRecord (flds, opacity, hints); loc }
  | Token (Op ",", _) :: obs -> process_self_record opacity hints flds ctx obs loc
  | Term tm :: Token (Colon, _) :: Term ty :: obs ->
      process_self_record opacity hints (Snoc (flds, process_codata_field ctx tm ty)) ctx obs loc
  | _ -> invalid "self record"

let process_record ctx obs loc =
  let attrs, obs =
    match obs with
    | Token (Sig, _) :: obs -> get_attributes obs
    | _ -> invalid "record" in
  let opacity, hints = process_record_attributes attrs in
  match obs with
  | Term x :: Token (Mapsto, (_, mapstoloc)) :: Token (LParen, _) :: obs ->
      emit ?loc:mapstoloc (Deprecated "'sig … ↦' for higher records: use self variables");
      with_loc x.loc @@ fun () ->
      let vars =
        process_var_list x [ (locate_opt None None, []) ]
        <|> Parse_error "invalid higher record specification" in
      let (Wrap vars) = Vec.of_list (var_names vars) in
      let (Bplus ac) = Fwn.bplus (Vec.length vars) in
      let ctx = Bwv.append ac ctx vars in
      let (Any_tel tel) = process_tel ctx obs in
      Range.locate (Raw.Record (locate_opt x.loc (namevec_of_vec ac vars), tel, opacity, hints)) loc
  (* A field of a self-record, such as "x .fst", is an application of a self variable to a field; an application of identifiers, such as "fst snd", is instead a group of fields sharing a type. *)
  | Token (LParen, _) :: (Term { value = App { arg = { value = Field _; _ }; _ }; _ } :: _ as obs)
    -> process_self_record opacity hints Emp ctx obs loc
  | Token (LParen, _) :: obs ->
      let ctx = Bwv.snoc ctx None in
      let (Any_tel tel) = process_tel ctx obs in
      Range.locate (Raw.Record ({ value = [ locate_opt None None ]; loc }, tel, opacity, hints)) loc
  | _ -> invalid "record"

let rec pp_record_fields prews accum obs =
  match obs with
  (* If the user ended with a trailing comma, don't print it, but do print its whitespace. *)
  | [ Token (Op ",", (wscomma, _)); Token (RParen, (wsrparen, _)) ] ->
      (accum ^^ optional (pp_ws `None) prews ^^ pp_ws `Nobreak wscomma ^^ Token.pp RParen, wsrparen)
  (* If the user ended without a trailing comma, don't add one. *)
  | [ Token (RParen, (wsrparen, _)) ] ->
      (accum ^^ optional (pp_ws `Nobreak) prews ^^ Token.pp RParen, wsrparen)
  (* If the previous field ended with a comma, print it. *)
  | Token (Op ",", (wscomma, _)) :: obs ->
      pp_record_fields (Some wscomma)
        (accum ^^ optional (pp_ws `None) prews ^^ Token.pp (Op ","))
        obs
  (* Now we're on a field. *)
  | Term var :: Token (Colon, (wscolon, _)) :: Term body :: obs ->
      let pvar, wvar = pp_term var in
      let pbody, wbody = pp_term body in
      pp_record_fields (Some wbody)
        (accum
        ^^ optional (pp_ws `Break) prews
        ^^ ifflat
             (group
                (nest 2
                   (pvar ^^ pp_ws `Nobreak wvar ^^ Token.pp Colon ^^ pp_ws `Nobreak wscolon ^^ pbody)))
             (group
                (nest 4
                   (blank 2
                   ^^ pvar
                   ^^ pp_ws `Nobreak wvar
                   ^^ Token.pp Colon
                   ^^ pp_ws `Nobreak wscolon
                   ^^ pbody))))
        obs
  | _ -> invalid "record"

let pp_record _triv obs =
  let withattr, wsattr, obs =
    match pp_case_keyword Sig obs with
    | Some (psig, wssig, obs) -> pp_attributes psig wssig obs
    | None -> invalid "record" in
  let withlparen, wslparen, obs =
    match obs with
    | Term x :: Token (Mapsto, (wsmapsto, _)) :: Token (LParen, (wslparen, _)) :: obs ->
        let px, wx = pp_term x in
        ( withattr
          ^^ group
               (pp_ws `Break wsattr
               ^^ px
               ^^ pp_ws `Nobreak wx
               ^^ Token.pp Mapsto
               ^^ pp_ws `Nobreak wsmapsto
               ^^ Token.pp LParen),
          wslparen,
          obs )
    | Token (LParen, (wslparen, _)) :: obs ->
        (withattr ^^ pp_ws `Nobreak wsattr ^^ Token.pp LParen, wslparen, obs)
    | _ -> invalid "record" in
  match obs with
  | [ Token (RParen, (wsrparen, _)) ] ->
      (* The empty record type fits all on one line *)
      (withlparen ^^ pp_ws `None wslparen ^^ Token.pp RParen, empty, wsrparen)
  | _ ->
      let doc, ws = pp_record_fields None empty obs in
      (withlparen, pp_ws `Break wslparen ^^ doc, ws)

let () =
  make record
    {
      name = "record";
      tree =
        Closed_entry
          (eop Sig
             (Inner
                (attributes
                   (fun () ->
                     {
                       empty_branch with
                       ops = oflist [ (LParen, record_fields ()) ];
                       term = Some (singleton Mapsto (op LParen (record_fields ())));
                     })
                   ())));
      processor = (fun ctx obs loc -> process_record ctx obs loc);
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "record"));
      print_term = None;
      print_case = Some pp_record;
      is_case = (fun _ -> true);
    }

(* ********************
   Datatypes
   ******************** *)

type (_, _, _) identity += Data : (closed, No.plus_omega, closed) identity

let data : (closed, No.plus_omega, closed) notation = (Data, Outfix)

let rec data_constrs bar_ok =
  Inner
    {
      empty_branch with
      ops =
        (if bar_ok then
           oflist [ (Op "|", Lazy (lazy (data_constrs false))); (RBracket, Done_closed data) ]
         else TokMap.empty);
      term =
        Some
          (oflist
             [
               (Op "|", Lazy (lazy (data_constrs false)));
               (RBracket, Done_closed data);
               ( Colon,
                 terms [ (Op "|", Lazy (lazy (data_constrs false))); (RBracket, Done_closed data) ]
               );
             ]);
    }

(* Extract all the typed arguments of a constructor given before its colon. *)
let constr_tel : type lt ls rt rs.
    (lt, ls, rt, rs) parse located ->
    Constr.t located
    * (string option located list * string located list located * wrapped_parse) list =
 fun tel ->
  match split_params "constructor argument" tel [] with
  | Wrap { value = Constr (c, _); loc }, params ->
      ( { value = Constr.intern c; loc },
        List.map (fun { vars; modality; ty } -> (List.map fst vars, modality, ty)) params )
  | Wrap { loc; _ }, _ -> fatal ?loc (Parse_error "invalid constructor")

let rec process_dataconstr : type n.
    (string option, n) Bwv.t ->
    (string option located list * string located list located * wrapped_parse) list ->
    wrapped_parse option ->
    n Raw.dataconstr =
 fun ctx tel_args ty ->
  match (tel_args, ty) with
  | (vars, modality, argty) :: tel_args, _ ->
      process_dataconstr_vars ctx vars (Some (modality, argty)) tel_args ty
  | [], Some (Wrap ty) -> (
      (* A constructor whose type is an ordinary pi-type takes the domains of that pi-type as its arguments.  We find them in the parse tree, rather than processing the pi-type and taking it apart, so that a group of variables sharing a type, such as "(x y : A) → B", becomes the same telescope as the arguments "(x y : A)" would. *)
      match ty.value with
      | Notn ((Parens, _), n) -> (
          match args n with
          | [ Token (LParen, _); Term body; Token (RParen, _) ] ->
              process_dataconstr ctx [] (Some (Wrap body))
          | _ ->
              (* This will be a typechecking error, since a tuple can't be the output of a dataconstr, but we leave it to the typechecker to report. *)
              Dataconstr (Emp, Some (process ctx ty)))
      | Notn ((Arrow, _), n) ->
          let doms, _, (dim, _), cod = get_pi `First (args n) in
          if dim.value = "" then
            let tel_args =
              List.filter_map
                (function
                  | Dep { vars = []; _ } -> None
                  | Dep { vars; modality; ty; implicit = `Explicit; _ } ->
                      let modality = process_modality modality in
                      Some (List.map fst vars, modality, ty)
                  | Dep { implicit = `Implicit; _ } ->
                      fatal (Unimplemented "general implicit function-types")
                  | Nondep { ty; _ } -> Some ([ locate_opt None None ], locate_opt None [], ty))
                doms in
            process_dataconstr ctx tel_args (Some cod)
          else
            (* This will be a typechecking error, since a dataconstr can't have a higher function-type, but we leave it to the typechecker to report. *)
            Dataconstr (Emp, Some (process ctx ty))
      | _ -> Dataconstr (Emp, Some (process ctx ty)))
  | [], None -> Dataconstr (Emp, None)

and process_dataconstr_vars : type n.
    (string option, n) Bwv.t ->
    string option located list ->
    (* We only carry the modality and type if we are at the first variable in the list. *)
    (string located list located * wrapped_parse) option ->
    (string option located list * string located list located * wrapped_parse) list ->
    wrapped_parse option ->
    n Raw.dataconstr =
 fun ctx vars argty tel_args ty ->
  match vars with
  | [] -> process_dataconstr ctx tel_args ty
  | x :: xs -> (
      match argty with
      | Some (modality, Wrap argty) ->
          (* The type is shared by all the variables, so we process it only once, in the scope outside all of them. *)
          let arg = process ctx argty in
          let (Dataconstr (args, body)) =
            process_dataconstr_vars (Bwv.snoc ctx x.value) xs None tel_args ty in
          Dataconstr (Ext (x, modality, arg, args), body)
      | None ->
          (* The remaining variables that share the type of the previous one. *)
          let (Dataconstr (args, body)) =
            process_dataconstr_vars (Bwv.snoc ctx x.value) xs None tel_args ty in
          Dataconstr (Same (x, args), body))

let rec process_data : type n.
    Variables.hints ->
    (Constr.t located * n Raw.dataconstr located) Bwd.t ->
    (string option, n) Bwv.t ->
    observation list ->
    Asai.Range.t option ->
    n check located =
 fun hints constrs ctx obs loc ->
  match obs with
  (* Found all the constructors, done *)
  | [ Token (RBracket, _) ] -> { value = Raw.Data (constrs, hints); loc }
  (* Found the next constructor. *)
  | Token (Op "|", _) :: Term tel :: obs ->
      (* The constructor might have an explicit type given by a colon. *)
      let ty, obs =
        match obs with
        | Token (Colon, _) :: Term ty :: obs -> (Some (Wrap ty), obs)
        | _ -> (None, obs) in
      let c, tel_args = constr_tel tel in
      (* Duplicate constructors are reported when typechecking, so that other errors can be reported too. *)
      let dc = process_dataconstr ctx tel_args ty in
      process_data hints (Snoc (constrs, (c, locate_opt tel.loc dc))) ctx obs loc
  | _ -> invalid "data"

let rec pp_data_constrs first prews accum obs =
  match obs with
  | [ Token (RBracket, (wsrbrack, _)) ] ->
      (accum ^^ optional (pp_ws `Nobreak) prews ^^ Token.pp RBracket, wsrbrack)
  | Token (Op "|", (wsbar, _)) :: Term constr :: obs ->
      let pconstr, wconstr = pp_term constr in
      let pconstr, wconstr, obs =
        match obs with
        | Token (Colon, (wscolon, _)) :: Term ty :: obs ->
            let pty, wty = pp_term ty in
            ( align
                (group
                   (pconstr
                   ^^ pp_ws `Break wconstr
                   ^^ Token.pp Colon
                   ^^ pp_ws `Nobreak wscolon
                   ^^ pty)),
              wty,
              obs )
        | _ -> (pconstr, wconstr, obs) in
      pp_data_constrs false (Some wconstr)
        (accum
        ^^ optional (pp_ws `Break) prews
        (* Don't print the starting bar if we're in flat mode *)
        ^^ ifflat
             (group
                (nest 2
                   ((if first then pp_ws `None wsbar else Token.pp (Op "|") ^^ pp_ws `Nobreak wsbar)
                   ^^ pconstr)))
             (group (nest 2 (Token.pp (Op "|") ^^ pp_ws `Nobreak wsbar ^^ pconstr))))
        obs
  | _ -> invalid "data"

let pp_data _triv obs =
  match pp_case_keyword Data obs with
  | Some (pdata, wsdata, obs) -> (
      let withattr, wsattr, obs = pp_attributes pdata wsdata obs in
      match obs with
      (* The empty datatype fits all on one line *)
      | [ Token (LBracket, (wslbrack, _)); Token (RBracket, (wsrbrack, _)) ] ->
          ( withattr
            ^^ pp_ws `Nobreak wsattr
            ^^ Token.pp LBracket
            ^^ pp_ws `None wslbrack
            ^^ Token.pp RBracket,
            empty,
            wsrbrack )
      | Token (LBracket, (wslbrack, _)) :: obs ->
          let doc, ws = pp_data_constrs true None empty (must_start_with (Op "|") obs) in
          (withattr ^^ pp_ws `Nobreak wsattr ^^ Token.pp LBracket, pp_ws `Break wslbrack ^^ doc, ws)
      | _ -> invalid "data")
  | None -> invalid "data"

let () =
  make data
    {
      name = "data";
      tree =
        Closed_entry
          (eop Data
             (Inner
                (attributes
                   (fun () -> { empty_branch with ops = oflist [ (LBracket, data_constrs true) ] })
                   ())));
      processor =
        (fun ctx obs loc ->
          match obs with
          | Token (Data, _) :: obs -> (
              let attrs, obs = get_attributes obs in
              let hints = process_data_attributes attrs in
              match obs with
              | [ Token (LBracket, _); Token (RBracket, _) ] ->
                  { value = Raw.Data (Emp, hints); loc }
              | Token (LBracket, _) :: obs ->
                  process_data hints Emp ctx (must_start_with (Op "|") obs) loc
              | _ -> invalid "data")
          | _ -> invalid "data");
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "data"));
      print_term = None;
      print_case = Some pp_data;
      is_case = (fun _ -> true);
    }

(* ********************
   Equational reasoning (hack)
 ******************** *)

type (_, _, _) identity += Calc : (closed, No.plus_omega, closed) identity

let calc : (closed, No.plus_omega, closed) notation = (Calc, Outfix)

(* The proof of a step can start with ← (or <-) to indicate that it proves the reversed equality. *)
let rec calc_steps by_ok =
  Bwd.prepend
    (if by_ok then Snoc (Emp, (Token.Ident [ "by" ], Lazy (lazy (calc_proof ())))) else Emp)
    [ (Op "=", Lazy (lazy (calcs true))); (Ident [ "∎" ], Done_closed calc) ]

and calcs by_ok = terms (calc_steps by_ok)

and calc_proof () =
  Inner
    {
      empty_branch with
      ops =
        oflist [ (Ident [ "←" ], Lazy (lazy (calcs false))); (Op "<-", Lazy (lazy (calcs false))) ];
      term = Some (oflist (calc_steps false));
    }

let rec process_calcs : type n.
    n synth located ->
    (n check located * (n check located * [ `Plain | `Reversed ]) option) Bwd.t ->
    (string option, n) Bwv.t ->
    observation list ->
    Asai.Range.t option ->
    n check located =
 fun x rest ctx obs loc ->
  match obs with
  | Token (Op "=", _) :: Term y :: obs -> (
      let y = process ctx y in
      match obs with
      | Token (Ident [ "by" ], _) :: Token ((Ident [ "←" ] | Op "<-"), _) :: Term e :: obs ->
          let e = process ctx e in
          process_calcs x (Snoc (rest, (y, Some (e, `Reversed)))) ctx obs loc
      | Token (Ident [ "by" ], _) :: Term e :: obs ->
          let e = process ctx e in
          process_calcs x (Snoc (rest, (y, Some (e, `Plain)))) ctx obs loc
      | _ -> process_calcs x (Snoc (rest, (y, None))) ctx obs loc)
  | [ Token (Ident [ "∎" ], _) ] -> locate (Synth (Calc (x, Bwd.to_list rest))) loc
  | _ -> invalid "calc"

let rec pp_calcs : Whitespace.t list -> observation list -> document * Whitespace.t list =
 fun ws obs ->
  match obs with
  | Token (Op "=", (wseq, _)) :: Term y :: obs ->
      let py, wy = pp_term y in
      let peq = pp_ws `Hard ws ^^ hang 2 (group (Token.pp (Op "=") ^^ pp_ws `Nobreak wseq ^^ py)) in
      let pby, w, obs =
        match obs with
        | Token (Ident [ "by" ], (wby, _))
          :: Token ((Ident [ "←" ] | Op "<-"), (wrev, _))
          :: Term e
          :: obs ->
            let pe, we = pp_term e in
            ( nest 4
                (pp_ws `Hard wy
                ^^ hang 2
                     (group
                        (Token.pp (Ident [ "by" ])
                        ^^ pp_ws `Nobreak wby
                        ^^ utf8string (Display.alt_char "←" "<-")
                        ^^ pp_ws `Nobreak wrev
                        ^^ pe))),
              we,
              obs )
        | Token (Ident [ "by" ], (wby, _)) :: Term e :: obs ->
            let pe, we = pp_term e in
            ( nest 4
                (pp_ws `Hard wy
                ^^ hang 2 (group (Token.pp (Ident [ "by" ]) ^^ pp_ws `Nobreak wby ^^ pe))),
              we,
              obs )
        | _ -> (empty, wy, obs) in
      let rest, wrest = pp_calcs w obs in
      (peq ^^ pby ^^ rest, wrest)
  | [ Token (Ident [ "∎" ], (wqed, _)) ] -> (pp_ws `Nobreak ws ^^ Token.pp (Ident [ "∎" ]), wqed)
  | _ -> invalid "calc"

let () =
  make calc
    {
      name = "calc";
      tree = Closed_entry (eop (Ident [ "calc" ]) (calcs false));
      processor =
        (fun ctx obs loc ->
          match obs with
          | Token (Ident [ "calc" ], _) :: Term x :: obs ->
              let x = process_synth ctx x "first calc term" in
              process_calcs x Emp ctx obs loc
          | _ -> invalid "calc");
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "calc"));
      print_term = None;
      print_case =
        Some
          (fun _ obs ->
            match obs with
            | Token (Ident [ "calc" ], (wscalc, _)) :: Term x :: obs ->
                let px, wx = pp_term x in
                let pcalcs, wcalcs = pp_calcs wx obs in
                ( Token.pp (Ident [ "calc" ]),
                  nest 2 (pp_ws `Hard wscalc ^^ px ^^ group pcalcs),
                  wcalcs )
            | _ -> invalid "calc");
      is_case = (fun _ -> true);
    }

(* ********************
   Keys (temporary)
   ******************** *)

type (_, _, _) identity += Key : (No.strict opn, No.plus_omega, closed) identity

let key : (No.strict opn, No.plus_omega, closed) notation = (Key, Postfix No.plus_omega)

let () =
  make key
    {
      name = "key";
      tree = Open_entry (eop (Op "@<") (term (Op ">") (done_open key)));
      processor = (fun _ctx _obs _loc -> fatal (Unimplemented "parsing keys"));
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "key"));
      print_term =
        Some
          (fun obs ->
            match obs with
            | [
             Term tm;
             Token (Op "@<", (wsatlt, _));
             Term { value = Ident ([ key ], wskey); loc = _ };
             Token (Op ">", (wsgt, _));
            ] ->
                let ptm, wtm = pp_term tm in
                ( ptm
                  ^^ pp_ws `Break wtm
                  ^^ Token.pp (Op "@<")
                  ^^ pp_ws `None wsatlt
                  ^^ utf8string key
                  ^^ pp_ws `None wskey
                  ^^ Token.pp (Op ">"),
                  wsgt )
            | _ -> invalid "key");
      print_case = None;
      is_case = (fun _ -> false);
    }

(* The omission marker "⋯", which the unparser displays in place of a subterm too deep to fit in the display size, is parsed only so that we can give a helpful error message about it.  (The marker in a let-only with elided clauses is part of the let-only notation.) *)
let () =
  make Postprocess.omitted
    {
      name = "omitted";
      tree = Closed_entry (eop Omitted (Done_closed Postprocess.omitted));
      processor =
        (fun _ _ loc ->
          fatal ?loc (Display_only_syntax "'⋯', which marks a part of a term omitted from display"));
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "omitted"));
      print_term =
        Some
          (function
          | [ Token (Omitted, (ws, _)) ] -> (Token.pp Omitted, ws)
          | _ -> invalid "omitted");
      print_case = None;
      is_case = (fun _ -> false);
    }

(* ********************
   Generating the state
 ******************** *)

(* The universe notations are the only builtins that depend on the mode theory, which isn't known until the type theory options have been fixed (see Options), and on the names that a source gives to its modes.  So they are created separately when needed, rather than along with the rest of the builtins at startup, and added to the notations of each source separately, by enter_universes, when it enters the type theory.  We create only one notation for each mode and name, so that sources giving a mode the same name share its notation. *)
module UniverseMap = Mode.Map.Make (struct
  type ('b, 'mode) t = 'b StringMap.t
end)

let universe_notations : (closed, No.plus_omega, closed) notation UniverseMap.t ref =
  ref UniverseMap.empty

(* The universe notation of a mode, under the name it has in the current source. *)
let universe : type mode. mode Mode.t -> (closed, No.plus_omega, closed) notation =
 fun mode ->
  let name = Mode.name mode in
  let named =
    Option.value ~default:StringMap.empty (UniverseMap.find_opt mode !universe_notations) in
  match StringMap.find_opt name named with
  | Some universe -> universe
  | None ->
      let universe = (UU (mode, name), Outfix) in
      make universe
        {
          name = "universe";
          tree = Closed_entry (eop (Ident [ name ]) (Done_closed universe));
          processor =
            (fun _ obs loc ->
              match obs with
              | [ Token (Ident [ uname ], _) ] when uname = name -> { value = Synth (UU mode); loc }
              | _ -> invalid ?loc "universe");
          pattern = (fun _ loc -> fatal ?loc (Invalid_notation_in_pattern "universe"));
          (* Universes are never part of case trees. *)
          print_term =
            Some
              (function
              | [ Token (Ident [ name ], (wstype, _)) ] -> (string name, wstype)
              | _ -> invalid "universe");
          print_case = None;
          is_case = (fun _ -> false);
        };
      universe_notations :=
        UniverseMap.add mode (StringMap.add name universe named) !universe_notations;
      universe

(* Add the universe notations to the notations of the current source, under the names that it gives to the modes. *)
let enter_universes () =
  List.iter (fun (_, Mode.Wrap mode) -> Scope.Situation.add (universe mode)) (Mode.all ())

let install () =
  Scope.(
    Situation.add Postprocess.parens;
    Situation.add Postprocess.braces;
    Situation.add letin;
    Situation.add letrec;
    Situation.add letonly;
    Situation.add asc;
    Situation.add ascvar;
    Situation.add abs;
    Situation.add cubeabs;
    Situation.add arrow;
    Situation.add dblarrow;
    Situation.add coloneq;
    Situation.add comatch;
    Situation.add Postprocess.dot;
    Situation.add Postprocess.omitted;
    Situation.add implicit_mtch;
    Situation.add explicit_mtch;
    Situation.add mtchlam;
    Situation.add empty_co_match;
    Situation.add codata;
    Situation.add record;
    Situation.add data;
    Situation.add calc)
