open Bwd
open Bwd.Infix
open Util
open Tbwd
open Bwd_extra
open Dim
open Modal
open Core
open Tctx
open Origin
open Term
open Notation
open Builtins
open Reporter
open Printable
open Modalities
open Range
open Readback
module StringMap = Map.Make (String)

(* Extract the top codomain term from a CodCube.  Its filter must agree with the filter of the pi-type it came from, which identifies the dimension of the codomain's context entry with the (filtered) dimension of the cube of domains. *)
let cod_top : type dom modality mode n k a.
    (dom, modality, mode, k, n) Modality.filter_dim ->
    (n, dom * modality * mode * a) CodCube.t ->
    (mode, (a, (modality, k) dim_entry) snoc, kinetic) term =
 fun filter cods ->
  let (CodFam.Cod (cfilter, t)) = CodCube.find_top cods in
  let Eq = Modality.filter_uniq cfilter filter in
  t

let mktok (tok : Token.t) = Token (tok, ([], None))
let wstok (tok : Token.t) = Either.Left (tok, ([], None))
let sstok (tok : Token.t) (ss : string) = Either.Right ((tok, ([], None)), [ (unlocated ss, []) ])

(* A canonical type read back from a value of positive evaluation dimension is displayed with that dimension superscripted on its introducing keyword, as "data⁽ᵉ⁾ [ … ]".  This is display-only syntax: the parser doesn't accept a superscript there, since the only way to write such a type is to degenerate an undegenerated one. *)
let dimtok : type n. Token.t -> n D.t -> (token_ws, ss_token_ws) Either.t =
 fun tok dim ->
  match D.compare_zero dim with
  | Zero -> wstok tok
  | Pos _ -> sstok tok (string_of_dim dim)

(* A variable bound by an abstraction that has been peeled off, with the name it is displayed with, the name of its modality (empty for the identity), and whether it was anonymous. *)
type peeled = Peeled of { name : string; modality : string list; anon : bool }

(* A variable that a notation expects an argument to abstract over, with its name in the notation, the modality declared for it there (empty if none, as for a plain slot), and the implicitness with which the notation binds it.  An abstraction can only be peeled off if it has that implicitness.  If the argument doesn't abstract over the variable, it can be eta-expanded to do so, and then these are the name hint, the modality, and the implicitness of the new variable. *)
type binder_hint = {
  hint : string;
  hint_modality : string list;
  hint_implicit : [ `Explicit | `Implicit ];
}

(* Just the function part of an unparser (see below), so that one can be built with the usual values of its other fields by 'unparser_of_fn'.  It must be defined before 'unparser', so that the field name 'unparse' refers to the latter by default. *)
type unparse_fn = {
  unparse :
    'lt 'ls 'rt 'rs.
    ('lt, 'ls) No.iinterval -> ('rt, 'rs) No.iinterval -> ('lt, 'ls, 'rt, 'rs) parse located;
}

(* A "delayed" result of unparsing that needs only to know the tightness intervals to produce a result.  If it is the unparsing of a term, it can also peel off abstractions over the given variables from its front, returning the variables they bind and the delayed unparsing of the body; this is used to display it as an argument of a notation that binds variables.  With ~eta, if the term has fewer than that many abstractions at the front, the rest are supplied by eta-expansion. *)
type unparser = {
  implicitness : [ `Explicit | `Implicit ];
  unparse :
    'lt 'ls 'rt 'rs.
    ('lt, 'ls) No.iinterval -> ('rt, 'rs) No.iinterval -> ('lt, 'ls, 'rt, 'rs) parse located;
  peel : eta:bool -> binder_hint list -> (peeled list * unparser) option;
}

let no_peel : eta:bool -> binder_hint list -> (peeled list * unparser) option = fun ~eta:_ _ -> None

(* The usual sort of unparser: an explicit argument that isn't an abstraction that can be peeled off. *)
let unparser_of_fn ({ unparse } : unparse_fn) : unparser =
  { implicitness = `Explicit; unparse; peel = no_peel }

(* Match the arguments of the head in the definition of a notation against the arguments in a spine (or the variables in a pattern), according to their implicitness, and return the notation, the unparsers of the arguments for its slots in their order, the symbols to intersperse with them, and the remaining arguments.  An explicit argument of the notation matches the next explicit argument, skipping any hidden implicit ones before it, which would be inserted; and an implicit one matches the next implicit argument, hidden or not.  If an implicit argument that is being displayed would be skipped, or omitted by a placeholder in the notation, we don't use the notation, since the notation can't display it.  An argument that the notation abstracts over some of its variables is displayed as an abstraction over that many variables, whose body is the argument of the notation and whose variables are displayed at the slots of those variables.  With ~eta, which should be set when the head is a constant, an argument with fewer abstractions is eta-expanded to have enough: this is safe because when the notation was defined we checked that the constant's type has enough 0-dimensional pi-types at that argument, with the right implicitness, and it ensures that definitionally equal terms are displayed alike.  But a constructor can belong to many datatypes in which its arguments have different types, so then we only peel off abstractions that are actually there, and if there aren't enough the notation doesn't apply. *)
let match_notation : type x.
    ?droppable:(x -> bool) ->
    ?eta:bool ->
    (x -> [ `Implicit | `Explicit | `Hidden ]) ->
    (x -> unparser) ->
    User.notation ->
    x Bwd.t ->
    (User.notation * unparser list * x Bwd.t) option =
 fun ?(droppable = fun _ -> true) ?(eta = false) kind unparser_of
     ({ pat_slots; val_args; _ } as notn) args ->
  let open Monad.Ops (Monad.Maybe) in
  (* The modality declared for a variable bound by the notation, if it is the variable of a typed slot, split into generators so that it is displayed like the modality of an actual abstraction. *)
  let binder_hint (x, hint_implicit) =
    let hint_modality =
      List.find_map
        (function
          | User.Pattern.Typed { names = Else (y, _); modality; _ } when y = x ->
              Some (Modality.split_names_unloc (modality_strings modality.value))
          | _ -> None)
        pat_slots in
    { hint = x; hint_modality = Option.value hint_modality ~default:[]; hint_implicit } in
  (* There's probably a more efficient way to do this that doesn't involve converting to and from forwards lists, but this way is more natural and easier to understand, and I think this is unlikely to be a performance bottleneck. *)
  let rec take labels elts terms binders =
    match (labels, elts) with
    | [], _ -> return (terms, binders, elts)
    | _ :: _, [] -> None
    | label :: labels', x :: elts' -> (
        match (User.implicitness label, kind x) with
        | `Explicit, `Hidden -> take labels elts' terms binders
        | `Explicit, `Implicit -> None
        | `Implicit, `Explicit -> None
        | _ -> (
            match label with
            (* A placeholder in the definition of the notation omits the argument it matches, which must therefore be one that we can omit. *)
            | Arg (None, _) -> if droppable x then take labels' elts' terms binders else None
            | Arg (Some k, _) ->
                take labels' elts' (terms |> StringMap.add k (unparser_of x)) binders
            | Abs { binders = xs; body; _ } ->
                let* names, bodyx = (unparser_of x).peel ~eta (List.map binder_hint xs) in
                let binders =
                  List.fold_left2 (fun acc (x, _) n -> acc |> StringMap.add x n) binders xs names
                in
                take labels' elts' (terms |> StringMap.add body bodyx) binders)) in
  let* terms, binders, rest = take val_args (Bwd.to_list args) StringMap.empty StringMap.empty in
  let find k map = StringMap.find_opt k map <|> Anomaly "not found in match_notation" in
  let var name = unlocated (Ident ([ name ], [])) in
  let first =
    List.map
      (function
        | User.Pattern.Plain (k, _) -> (
            match StringMap.find_opt k terms with
            | Some x -> x
            | None ->
                let (Peeled { name; _ }) = find k binders in
                unparser_of_fn { unparse = (fun _ _ -> var name) })
        | Typed { names = Else (x, _); ty = Else (ty, _); _ } -> (
            let ty = find ty terms in
            match find x binders with
            (* A typed binder of an anonymous variable is displayed as just its type, like the domain of a non-dependent pi-type. *)
            | Peeled { anon = true; _ } -> ty
            | Peeled { name; anon = false; modality } ->
                let var_colon = Emp <: Term (var name) <: mktok Colon in
                let var_colon_modality =
                  match modality with
                  | [] -> var_colon
                  | _ :: _ -> var_colon <: unparse_modality_strings modality <: mktok (Op "|") in
                unparser_of_fn
                  {
                    unparse =
                      (fun _ _ ->
                        unlocated
                          (outfix ~notn:Postprocess.ascvar
                             ~inner:
                               (Multiple
                                  ( wstok LParen,
                                    var_colon_modality
                                    <: Term (ty.unparse No.Interval.entire No.Interval.entire),
                                    wstok RParen ))));
                  }))
      pat_slots in
  return (notn, first, Bwd.of_list rest)

(* If the head of an application spine of unparsed arguments is a constant or constructor, and it has an associated notation, and there are enough of the supplied arguments to instantiate the notation, split off that many arguments and return the notation, the arguments for its slots, the symbols to intersperse with them, and the remaining arguments.  The arguments have already been unparsed, so a hidden implicit argument has been omitted, and one that is displayed is in braces; it can't be displayed in a slot of a notation (see notation_of_spine), so the arguments split off must all be explicit. *)
let get_notation : type mode n s.
    [> `Term of (mode, n, s) term | `Constr of Constr.t ] ->
    unparser Bwd.t ->
    (Notation.t * unparser list * _ * unparser Bwd.t) option =
 fun head args ->
  let open Monad.Ops (Monad.Maybe) in
  let* notn =
    match head with
    | `Term (Const c) -> Scope.Situation.unparse (`Constant c)
    | `Constr c -> Scope.Situation.unparse (`Constr (c, Bwd.length args))
    (* TODO: Can we associate notations to Fields too? *)
    | _ -> None in
  let eta =
    match head with
    | `Term (Const _) -> true
    | _ -> false in
  let* { notn; inner_symbols; _ }, first, rest =
    match_notation ~eta
      (fun (x : unparser) -> (x.implicitness :> [ `Implicit | `Explicit | `Hidden ]))
      Fun.id notn args in
  let used = List.filteri (fun i _ -> i < Bwd.length args - Bwd.length rest) (Bwd.to_list args) in
  let* () =
    if List.exists (fun (x : unparser) -> x.implicitness = `Implicit) used then None else return ()
  in
  (* Constructors don't belong to a function-type, so their notation can't be applied to "more arguments" as a function.  Thus, if there are more arguments leftover, it means that the constructor is being used at a different datatype that takes a different number of arguments, and so the notation shouldn't be applied at all (just as if there were too few arguments). *)
  match (head, rest) with
  | `Constr _, Snoc _ -> None
  | _ -> return (notn, first, inner_symbols, rest)

(* Put parentheses around a term. *)
let parenthesize tm =
  unlocated
    (outfix ~notn:Postprocess.parens
       ~inner:(Multiple (wstok LParen, Snoc (Emp, Term tm), wstok RParen)))

let braceize tm =
  unlocated
    (outfix ~notn:Postprocess.braces
       ~inner:(Multiple (wstok LBrace, Snoc (Emp, Term tm), wstok RBrace)))

(* Put them only if they aren't there already *)
let parenthesize_maybe (tm : ('lt, 'ls, 'rt, 'rs) parse located) =
  match tm.value with
  | Notn ((Postprocess.Parens, _), _) -> tm
  | _ -> parenthesize tm

(* Whether a term is a notation with more than one piece whose token at the given edge is word-like.  Other terms, such as identifiers, are supposed to look like separate arguments, as is a notation consisting of a single token such as "Type"; while a notation whose edge is a term has to be parenthesized anyway on that side. *)
let word_like_notation : type lt ls rt rs.
    [ `Left | `Right ] -> (lt, ls, rt, rs) parse located -> bool =
 fun side tm ->
  match tm.value with
  | Notn (_, n) -> (
      match (side, args n) with
      | _, ([] | [ _ ]) -> false
      | `Left, (Token (tok, _) | Ss_token ((tok, _), _)) :: _ -> Token.word_like_edge `Left tok
      | `Right, obs -> (
          match List.rev obs with
          | Token (tok, _) :: _ -> Token.word_like_edge `Right tok
          (* A superscript follows the token, so the edge is not word-like. *)
          | _ -> false)
      | `Left, _ -> false)
  | _ -> false

let observations_of_symbols :
    unparser list ->
    [ `Single of Token.t | `Multiple of Token.t * Token.t option list * Token.t ] ->
    observations =
 fun args inner_symbols ->
  match inner_symbols with
  | `Single tok -> Single (wstok tok)
  | `Multiple (first, inner, last) ->
      Multiple
        ( wstok first,
          fst
            (List.fold_left
               (fun (acc, args) symbol ->
                 match (symbol, args) with
                 | Some tok, _ -> (Snoc (acc, mktok tok), args)
                 | None, tm :: args ->
                     (Snoc (acc, Term (tm.unparse No.Interval.entire No.Interval.entire)), args)
                 | None, [] -> fatal (Anomaly "missing argument in observations_of_symbols"))
               (Emp, args) inner),
          wstok last )

(* Whether a left-closed notation with the given symbols fits in a given left tightness interval.  Usually it fits in any interval; but if its initial token also begins a left-open notation, such as "- x" and "x - y", then when it follows a term the parser resolves the ambiguity in favor of the left-open notation (see Notation.merge_tree).  So in that case, like an application, it fits only in intervals containing +ω, and in particular it must be parenthesized as an application argument: "f (- x)" rather than "f - x". *)
let left_closed_fits (li : ('lt, 'ls) No.iinterval) inner_symbols =
  let (`Single tok | `Multiple (tok, _, _)) = inner_symbols in
  Option.is_none (Scope.Situation.left_opens tok)
  || Option.is_some (No.Interval.contains li No.plus_omega)

(* Unparse a notation together with all its arguments. *)
let unparse_notation : type left tight right lt ls rt rs.
    (left, tight, right) notation ->
    unparser list ->
    [ `Single of Token.t | `Multiple of Token.t * Token.t option list * Token.t ] ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun notn args inner_symbols li ri ->
  let t = tightness notn in
  (* Based on the fixity of the notation, we have to extract the first and/or last argument to treat differently.  In each case we also have to test whether the notation fits in the given tightness intervals, and if not, parenthesize it. *)
  match (left notn, right notn) with
  | Open _, Open _ -> (
      match List_extra.split_last args with
      | Some (first :: inner, last) -> (
          let inner = observations_of_symbols inner inner_symbols in
          match (No.Interval.contains li t, No.Interval.contains ri t) with
          | Some left_ok, Some right_ok ->
              let first = first.unparse li (interval_left notn) in
              let last = last.unparse (interval_right notn) ri in
              unlocated (infix ~notn ~first ~inner ~last ~left_ok ~right_ok)
          | _ ->
              let first = first.unparse No.Interval.entire (interval_left notn) in
              let last = last.unparse (interval_right notn) No.Interval.entire in
              let left_ok = No.minusomega_le t in
              let right_ok = No.minusomega_le t in
              parenthesize (unlocated (infix ~notn ~first ~inner ~last ~left_ok ~right_ok)))
      | _ -> fatal (Anomaly "missing arguments unparsing infix"))
  | Closed, Open _ -> (
      match List_extra.split_last args with
      | Some (inner, last) -> (
          let inner = observations_of_symbols inner inner_symbols in
          match (left_closed_fits li inner_symbols, No.Interval.contains ri t) with
          | true, Some right_ok ->
              let last = last.unparse (interval_right notn) ri in
              unlocated (prefix ~notn ~inner ~last ~right_ok)
          | _ ->
              let last = last.unparse (interval_right notn) No.Interval.entire in
              let right_ok = No.minusomega_le t in
              parenthesize (unlocated (prefix ~notn ~inner ~last ~right_ok)))
      | _ -> fatal (Anomaly "missing argument unparsing prefix"))
  | Open _, Closed -> (
      match args with
      | first :: inner -> (
          let inner = observations_of_symbols inner inner_symbols in
          match No.Interval.contains li t with
          | Some left_ok ->
              let first = first.unparse li (interval_left notn) in
              unlocated (postfix ~notn ~first ~inner ~left_ok)
          | _ ->
              let first = first.unparse No.Interval.entire (interval_left notn) in
              let left_ok = No.minusomega_le t in
              parenthesize (unlocated (postfix ~notn ~first ~inner ~left_ok)))
      | _ -> fatal (Anomaly "missing argument unparsing postfix"))
  | Closed, Closed ->
      let inner = observations_of_symbols args inner_symbols in
      if left_closed_fits li inner_symbols then unlocated (outfix ~notn ~inner)
      else parenthesize (unlocated (outfix ~notn ~inner))

(* Unparse a variable name. *)
let unparse_var : type lt ls rt rs. string -> (lt, ls, rt, rs) parse located =
 fun x -> unlocated (Ident ([ x ], []))

let unparse_var_with_implicitness : type lt ls rt rs.
    string * [ `Explicit | `Implicit ] -> (lt, ls, rt, rs) parse located = function
  | x, `Explicit -> unlocated (Ident ([ x ], []))
  | x, `Implicit -> braceize (unlocated (Ident ([ x ], [])))

(* Unparse a Bwd of variables to occur in an iterated abstraction.  If there is more than one variable, the result is an "application spine".  Can occur in any tightness interval that contains +ω. *)
let rec unparse_abs : type li ls ri rs.
    (string * [ `Explicit | `Implicit ]) Bwd.t ->
    (li, ls) No.iinterval ->
    (li, ls, No.plus_omega) No.lt ->
    (ri, rs, No.plus_omega) No.lt ->
    (li, ls, ri, rs) parse located =
 fun xs li left_ok right_ok ->
  match xs with
  | Emp -> fatal (Anomaly "missing abstractions")
  | Snoc (Emp, x) -> unparse_var_with_implicitness x
  | Snoc (xs, x) ->
      let fn = unparse_abs xs li left_ok (No.le_refl No.plus_omega) in
      let arg = unparse_var_with_implicitness x in
      unlocated (App { fn; arg; left_ok; right_ok })

let rec get_list : type mode n.
    (mode, n, kinetic) term -> (mode, n, kinetic) term Bwd.t -> (mode, n, kinetic) term Bwd.t option
    =
 fun tm elts ->
  match tm with
  | Term.Constr (c, _, []) when c = Constr.intern "nil" -> Some elts
  | Constr
      ( c,
        _,
        [ (Modal (carmod, carplus, car), `Explicit); (Modal (cdrmod, cdrplus, cdr), `Explicit) ] )
    when c = Constr.intern "cons" -> (
      (* Currently, only "cons" constructors with non-modal arguments can be printed using list syntax.  *)
      match
        ( Modality.compare_id (Modality.filter_modality carmod),
          Modality.compare_id (Modality.filter_modality cdrmod) )
      with
      | Eq, Eq ->
          let Plus_lock (Zero _, Zero), Plus_lock (Zero _, Zero) = (carplus, cdrplus) in
          get_list (CubeOf.find_top cdr) (Snoc (elts, CubeOf.find_top car))
      | _ -> None)
  | _ -> None

let rec get_bwd : type mode n.
    (mode, n, kinetic) term -> (mode, n, kinetic) term list -> (mode, n, kinetic) term Bwd.t option
    =
 fun tm elts ->
  match tm with
  | Term.Constr (c, _, []) when c = Constr.intern "emp" -> Some (Bwd.of_list elts)
  | Constr
      ( c,
        _,
        [ (Modal (rdcmod, rdcplus, rdc), `Explicit); (Modal (racmod, racplus, rac), `Explicit) ] )
    when c = Constr.intern "snoc" -> (
      (* Currently, only "snoc" constructors with non-modal arguments can be printed using bwd syntax.  *)
      match
        ( Modality.compare_id (Modality.filter_modality racmod),
          Modality.compare_id (Modality.filter_modality rdcmod) )
      with
      | Eq, Eq ->
          let Plus_lock (Zero _, Zero), Plus_lock (Zero _, Zero) = (racplus, rdcplus) in
          get_bwd (CubeOf.find_top rdc) (CubeOf.find_top rac :: elts)
      | _ -> None)
  | _ -> None

(* Data about metavariables we are currently unparsing *)

module MetaDefsData = struct
  type t = {
    (* The metavariables whose definitions we are currently unparsing. *)
    unparsing : Meta.WrapSet.t;
    (* Whether we are unparsing the definition of a metavariable and aren't yet inside any of its case-tree-only constructs.  We mark each outermost such construct (there can be more than one, e.g. in different fields of a tuple) with the attribute #(gen), so that if the user copies and re-enters it they will be warned that it is generative, and hence won't be equal to the original metavariable. *)
    pending_gen : bool;
  }

  let empty : t = { unparsing = Meta.WrapSet.empty; pending_gen = false }
end

module MetaDefs = struct
  include Algaeff.Reader.Make (MetaDefsData)

  (* Whether we are unparsing the definition of a metavariable, or of one of its "let rec" siblings.  In the latter case it is referred to directly (by an alias, see Check.check_letrec_bindings), and we display it by name just like a recursive occurrence of the metavariable in its own definition. *)
  let unparsing v =
    let { MetaDefsData.unparsing; _ } = read () in
    Meta.WrapSet.mem (Wrap v) unparsing
    || Meta.WrapSet.exists (fun (Wrap w) -> Meta.letrec_siblings w v) unparsing

  let run_empty f = run ~env:MetaDefsData.empty f

  (* Descend into the definition of a metavariable, adding it to the list of those whose definitions we are unparsing, and remembering that we are pending a "gen" attribute on its outermost case-tree-only constructs. *)
  let while_unparsing v f =
    scope (fun d -> { unparsing = Meta.WrapSet.add (Wrap v) d.unparsing; pending_gen = true }) f

  (* Add the attribute #(gen) to the observations of a case-tree-only construct, if it is an outermost one in the definition of a metavariable, and clear the pending flag for its subterms.  This must be wrapped around the unparsing of the subterms of the construct, since those might contain other such constructs, which should not be marked. *)
  let with_gen : type a. (observation Bwd.t -> a) -> a =
   fun f ->
    if (read ()).pending_gen then
      scope (fun d -> { d with pending_gen = false }) @@ fun () ->
      f
        (Emp
        <: mktok (Op "#")
        <: mktok LParen
        <: Term (unlocated (Ident ([ "gen" ], [])))
        <: mktok RParen)
    else f Emp
end

let () = MetaDefs.register_printer (function `Read -> Some "unhandled MetaDefs effect")

(* A metavariable inserted automatically to hold a bare case tree construct is displayed as its definition, which lives in the context of the metavariable.  So are other metavariables (such as those bound by let-bindings), if the user asks for it with "display let ≔ definitions".  If it has no definition (e.g. a hole, or because we are displaying an error that occurred while checking it), we fall back to its name.  We also use its name for occurrences inside its own definition, as in the constructor types of a datatype or a recursive let-binding. *)
let displayed_metadef : type mode x b s e.
    (mode, x, b, s) Meta.t -> (mode, b, s, e) meta_kind -> (mode, x, b, s) Metadef.t option =
 fun v kind ->
  match kind with
  (* A unification metavariable has no definition to display: once it is solved, it evaluates to its solution. *)
  | Unif_meta _ -> None
  | Global_meta ->
      if (Meta.is_bare v || Display.lets () = `Definitions) && not (MetaDefs.unparsing v) then
        match
          Reporter.discard_errors ~fallback:(fun () -> None) (fun () -> Some (Global.find_meta v))
        with
        | Some ({ tm = `Defined _; _ } as def) -> Some def
        | _ -> None
      else None

(* The solution of a unification metavariable, if it has one, which is displayed in its place. *)
let solved_unif : type mode x b l s.
    (mode, x, b, l) Meta.t -> (mode, b, l, s) meta_kind -> (mode, b, s) term option =
 fun _ -> function
  | Global_meta -> None
  | Unif_meta unif -> Global.unif_solution unif

(* A metavariable that would be displayed as its definition, but whose value in a given environment is stuck on a match, is displayed instead as that stuck value, which readback produces (see Readback.readback_val).  Occurrences inside its own definition don't arise there, since the stuck value is computed from the metavariable's definition rather than appearing in it. *)
let () =
  set_stuck_meta_shown { shown = (fun v -> Meta.is_bare v || Display.lets () = `Definitions) }

(* The full name of a metavariable, using the name currently in scope for the constant that owns it. *)
let meta_name : type mode x b s. (mode, x, b, s) Meta.t -> string =
 fun v -> Global.meta_name ~owner_name:(fun c -> String.concat "." (Scope.name_of c)) v

(* The name with which a variable whose value is a metavariable is displayed in place of being bound. *)
let meta_var_name : type mode x b s. (mode, x, b, s) Meta.t -> string =
 fun v -> if Display.metas () == `Numbered then meta_name v else "?"

(* That name as an unparsed Ident.  If it is a delayed metavariable, we notice that it is being displayed, so that a message containing it can point to the term it stands for. *)
let unparse_meta_name : type mode x b l s lt ls rt rs.
    (mode, x, b, l) Meta.t -> (mode, b, l, s) meta_kind -> (lt, ls, rt, rs) parse located =
 fun v kind ->
  (match kind with
  | Global_meta -> ()
  | Unif_meta unif ->
      Option.iter (Reporter.notice_delayed_meta (meta_var_name v)) (Global.delayed_unif_loc v unif));
  unlocated (Ident ([ meta_var_name v ], []))

(* Whether the elements of a type, given as a term, are type families, functions of another sort, or neither, as for Readback.sort_of_ty but without evaluating anything. *)
let rec sort_of_type_term : type mode a.
    ?isfunc:bool -> (mode, a, kinetic) term -> [ `Type | `Function | `Other ] =
 fun ?(isfunc = false) -> function
  | UU _ -> `Type
  | Pi { cods; _ } ->
      let (Cod (_, cod)) = CodCube.find_top cods in
      sort_of_type_term ~isfunc:true cod
  | _ -> if isfunc then `Function else `Other

(* Whether the context of a let-only has no clauses to display, because it contains only aliases and weakenings. *)
let rec letonly_empty : type mode i b. (mode, i, b) ordered_termctx -> bool = function
  | Emp _ -> true
  | Ext (ctx, { vars = Alias; _ }, _) -> letonly_empty ctx
  | Weaken (ctx, _) -> letonly_empty ctx
  | Ext _ | Lock _ -> false

(* Whether we expect a given term to synthesize, after being unparsed.  This applies to potential terms as well as kinetic ones, since a metavariable can be displayed as its definition, which is a potential term.  The set ~visiting contains the metavariables whose definitions we are inside of, whose occurrences are displayed by name. *)
let rec synths : type mode n s. (mode, n, s) term -> bool =
 fun tm ->
  match tm with
  (* A metavariable displayed as its definition synthesizes if that definition does, while one displayed as its name synthesizes. *)
  | Meta (v, kind, _) -> (
      match solved_unif v kind with
      | Some tm -> synths tm
      | None -> (
          match displayed_metadef v kind with
          | Some { tm = `Defined def; _ } ->
              (* When asking whether the definition synthesizes, we assume temporarily that we're unparsing that metavariable, so it doesn't again get displayed as its definition. *)
              MetaDefs.while_unparsing v @@ fun () -> synths def
          | _ -> true))
  (* The stuck value of a metavariable is unparsed as part of that metavariable's definition. *)
  | Stuck_meta (v, tm) -> MetaDefs.while_unparsing v @@ fun () -> synths tm
  | Var _ | Const _ | Field _ | UU _ | Inst _ | Pi _ -> true
  (* A let-only always synthesizes, since its body is ascribed if necessary. *)
  | Letonly _ -> true
  | Constr _ | Lam _ | Struct _ -> false
  (* Applications, actions, and let-bindings can also check.  They only synthesize if the appropriate one of their subterms does.  *)
  | App (_, fn, _, _, _, _) -> synths fn
  | Act (_, tm, _, _) -> synths tm
  | Let (_, _, body) -> synths body
  (* A key is either omitted from the display, or applied to its body as a postfix that requires the body to synthesize. *)
  | Key { tm; _ } -> synths tm
  (* These are just context-manipulating wrappers. *)
  | Unshift (_, _, tm) -> synths tm
  | Unact (_, tm) -> synths tm
  | Shift (_, _, tm) -> synths tm
  | Failed _ -> false
  (* Of the potential terms, a leaf synthesizes if its term does, while canonical types don't synthesize.  A match synthesizes if its discriminee does, and either it has an explicit motive or it is non-dependent and one of its branches synthesizes (giving the type of the match).  An implicitly dependent match doesn't synthesize, since its branches may have different types. *)
  | Realize tm -> synths tm
  | Canonical _ -> false
  | Match { tm; motive; branches; _ } -> (
      synths tm
      &&
      match motive with
      | `Explicit _ -> true
      | `Nondep ->
          Constr.Map.exists
            (fun _ -> function
              | Branch { tm; _ } -> synths tm
              | Failed_branch -> false)
            branches
      | `Implicit -> false)
  (* An omitted subterm prints as an atom. *)
  | Overflow -> true

(* If the insertion on a field is (1,0,1), we omit the numeric annotation. *)
let show_ins : type nk n k. (nk, n, k) insertion -> int list =
 fun ins ->
  match (D.compare_zero (cod_left_ins ins), D.compare_zero (cod_right_ins ins)) with
  | Zero, Pos i' -> (
      let (Is_suc (ipred, _, _)) = suc_pos i' in
      match D.compare_zero ipred with
      | Zero -> []
      | Pos _ -> ints_of_ins ins)
  | _ -> ints_of_ins ins

(* Given a term, extract its head and arguments as an application spine.  If the spine contains a field projection, stop there and return only the arguments after it, noting the field name and what it is applied to (which itself be another spine).  We don't include the modality, since modalities are not printed with applications.  An argument can be explicit, implicit (printed in braces), or a hidden cube of implicit arguments, which is printed as a dot unless it would be inserted automatically when re-parsing (see drop_inserted). *)
type (_, _) spine_arg =
  | Spine_arg :
      (('a, 'mode, 'modality, 'dom, 'an) plus_lock, ('a, 'an) Eq.t) Either.t
      * ('dom, 'an, 's) term
      * [ `Implicit | `Explicit | `Hidden ]
      -> ('a, 's) spine_arg

let rec get_spine : type mode a s.
    (mode, a, s) term ->
    [ `App of (mode, a, s) term * (a, kinetic) spine_arg Bwd.t
    | `Field of (mode, a, s) term * string * int list * (a, kinetic) spine_arg Bwd.t ] =
 fun tm ->
  match tm with
  | App
      ( _,
        fn,
        _,
        _,
        implicit,
        (* Modalities are not printed with applications *)
        Modal (type am) ((_modality, plus, arg) : _ * _ * (_, (_, am, kinetic) Term.term) CubeOf.t)
      ) -> (
      (* To append the entries in a cube to a Bwd, we iterate through it with a Bwd reference. *)
      let append_bwd args =
        let all_args = not (synths (CubeOf.find_top arg)) in
        let s = ref args in
        CubeOf.miter
          {
            it =
              (fun fa [ (x : (_, am, kinetic) Term.term) ] ->
                match (implicit, Display.implicits (), is_id_sface fa, all_args) with
                (* All the arguments of an implicit application are implicit, and are hidden unless the user has asked to display implicit arguments.  A hidden cube of them is recorded once, by its top face. *)
                | `Implicit, `Hide, Some _, _ -> s := Snoc (!s, Spine_arg (Left plus, x, `Hidden))
                | `Implicit, `Hide, None, _ -> ()
                | `Implicit, `Show, _, _ -> s := Snoc (!s, Spine_arg (Left plus, x, `Implicit))
                (* The boundary of an explicit application is hidden in the same way, unless it is needed because the primary argument doesn't synthesize. *)
                | `Explicit, `Hide, None, false -> ()
                | `Explicit, _, None, _ -> s := Snoc (!s, Spine_arg (Left plus, x, `Implicit))
                | `Explicit, _, Some _, _ -> s := Snoc (!s, Spine_arg (Left plus, x, `Explicit)));
          }
          [ arg ];
        !s in
      match get_spine fn with
      | `App (head, args) -> `App (head, append_bwd args)
      | `Field (head, fld, ins, args) -> `Field (head, fld, ins, append_bwd args))
  (* A field projection's head has the same energy as the projection. *)
  | Field (_, Modal (fm, plus_lock, head), fld, ins) -> (
      match Modality.compare_id fm with
      | Eq ->
          let Eq = plus_lock_id plus_lock in
          `Field (head, Field.to_string fld, show_ins ins, Emp)
      (* A nonidentity modal projection is not folded into the spine; it is unparsed as an opaque head, which routes back to the modal-field case of 'unparse'. *)
      | Neq -> `App (tm, Emp))
  (* We look through identity degeneracies and keys. *)
  | Act (_, body, s, _) -> (
      match is_id_deg s with
      | Some _ -> get_spine body
      | None -> `App (tm, Emp))
  | Key { tm = body; cell; plus_src; plus_tgt } -> (
      (* MODALTODO: this only looks through identity keys of identity modalities.  Can/should we look through others?  Doing so alters the modes. *)
      match (Modalcell.compare_id2 cell, plus_tgt, plus_src) with
      | Eq, Plus_with_locks (Zero, Zero _), Plus_lock (Zero _, Zero) -> get_spine body
      | _ -> `App (tm, Emp))
  | tm -> `App (tm, Emp)

(* A hidden cube of implicit arguments in a spine is omitted entirely if re-parsing would insert it automatically, namely if it is followed by an explicit argument (perhaps after other hidden ones) or, when [dots_at_end] is false, by a field projection.  Otherwise it is displayed as a dot, which inserts it explicitly. *)
let drop_inserted : type a s. dots_at_end:bool -> (a, s) spine_arg Bwd.t -> (a, s) spine_arg Bwd.t =
 fun ~dots_at_end args ->
  let rec go droppable acc = function
    | Bwd.Emp -> acc
    | Bwd.Snoc (args, (Spine_arg (_, _, `Hidden) as arg)) ->
        if droppable then go true acc args else go false (arg :: acc) args
    | Bwd.Snoc (args, (Spine_arg (_, _, `Explicit) as arg)) -> go true (arg :: acc) args
    | Bwd.Snoc (args, (Spine_arg (_, _, `Implicit) as arg)) -> go false (arg :: acc) args in
  Bwd.of_list (go (not dots_at_end) [] args)

let spine_arg_kind (Spine_arg (_, _, i)) = i

(* If the head of an application spine is a constant with an associated notation, match its arguments against the spine. *)
let notation_of_spine : type mode a s.
    ((a, kinetic) spine_arg -> unparser) ->
    (mode, a, s) term ->
    (a, kinetic) spine_arg Bwd.t ->
    (User.notation * unparser list * (a, kinetic) spine_arg Bwd.t) option =
 fun unparser_of head args ->
  let open Monad.Ops (Monad.Maybe) in
  let* notn =
    match head with
    | Const c -> Scope.Situation.unparse (`Constant c)
    | _ -> None in
  match_notation ~eta:true
    ~droppable:(fun x -> spine_arg_kind x <> `Implicit)
    spine_arg_kind unparser_of notn args

(* A notation for a constructor is associated to the number of arguments in its definition, which may or may not include its implicit ones, so we try all the numbers that it could be, starting with the smallest, so as to prefer a notation that doesn't display hidden implicit arguments.  Since a constructor is always fully applied, the notation must use all the arguments, apart from hidden implicit ones that would be inserted. *)
let notation_of_constr : type x.
    ?droppable:(x -> bool) ->
    (x -> [ `Implicit | `Explicit | `Hidden ]) ->
    (x -> unparser) ->
    Constr.t ->
    x Bwd.t ->
    (User.notation * unparser list) option =
 fun ?droppable kind unparser_of c args ->
  let explicit = Bwd.fold_left (fun n x -> if kind x = `Explicit then n + 1 else n) 0 args in
  let rec go k =
    if k > Bwd.length args then None
    else
      match
        Option.bind
          (Scope.Situation.unparse (`Constr (c, k)))
          (fun notn -> match_notation ?droppable kind unparser_of notn args)
      with
      | Some (notn, first, rest) when Bwd.for_all (fun x -> kind x = `Hidden) rest ->
          Some (notn, first)
      | _ -> go (k + 1) in
  go explicit

(* Build a field projection "x .fld" as a parse tree, for use as the "self" pattern in unparsing codatatypes and records.  It is built in the "entire" tightness interval and packed existentially into an observation at the call site. *)
let unparse_field_app (x : string) (fld : string) (pbij : string list) :
    (No.minus_omega, No.nonstrict, No.minus_omega, No.nonstrict) parse located =
  match
    ( No.Interval.contains No.Interval.entire No.plus_omega,
      No.Interval.contains No.Interval.entire No.plus_omega )
  with
  | Some left_ok, Some right_ok ->
      let fn = unparse_var x in
      let arg = unlocated (Field (fld, pbij, [])) in
      unlocated (App { fn; arg; left_ok; right_ok })
  | _ -> fatal (Anomaly "impossible interval in unparse_field_app")

(* Wrap an already-unparsed term in the modal variable ascription "(inner :f| _)", which annotates a modal field projection or declaration with its locking modality f.  The modality must not be the identity. *)
let unparse_modal_ascription : type dom f mode lt ls rt rs.
    (No.minus_omega, No.nonstrict, No.minus_omega, No.nonstrict) parse located ->
    (dom, f, mode) Modality.t ->
    (lt, ls, rt, rs) parse located =
 fun inner fm ->
  unlocated
    (outfix ~notn:Postprocess.ascvar
       ~inner:
         (Multiple
            ( Left (LParen, ([], None)),
              Emp
              <: Term inner
              <: mktok Colon
              <: unparse_modality_name fm
              <: mktok (Op "|")
              <: Term (unlocated (Placeholder [])),
              Left (RParen, ([], None)) )))

(* Build the "self" pattern of a codatatype or record field declaration: "x .fld" for an ordinary field, or "(x :f| _) .fld" for a field modal over an adjunction whose left adjoint is f, matching the surface syntax that declares it.  The pbij suffix is as in unparse_field_app. *)
let unparse_field_decl : type a f g b.
    string ->
    (a, f, g, b) Modalcell.adjunction ->
    string ->
    string list ->
    (No.minus_omega, No.nonstrict, No.minus_omega, No.nonstrict) parse located =
 fun x adj fld pbij ->
  match Modalcell.compare_adjunction_id adj with
  | Eq -> unparse_field_app x fld pbij
  | Neq -> (
      match
        ( No.Interval.contains No.Interval.entire No.plus_omega,
          No.Interval.contains No.Interval.entire No.plus_omega )
      with
      | Some left_ok, Some right_ok ->
          let fn = unparse_modal_ascription (unparse_var x) (Modalcell.adj_left adj) in
          let arg = unlocated (Field (fld, pbij, [])) in
          unlocated (App { fn; arg; left_ok; right_ok })
      | _ -> fatal (Anomaly "impossible interval in unparse_field_decl"))

(* A constant is displayed by name, so a variable with the same name in scope would capture it.  We regard the constants as bound at the very beginning of the context.  Thus, a variable bound in the term being displayed that would capture a constant is renamed, as it would be if it would capture another variable.  But we only rename it if the term actually mentions that constant, which we notice when displaying the constant; we then display the whole term again with the captured names reserved, so that those variables get other names.  The variables of the context in which the term is displayed, by contrast, can't be renamed, since the user knows them by their names.  So instead we display a constant with the same name as one of them with the prefix "_root_", which skips past the local variables when resolving a name.  We do this even where that variable is not in scope, such as in the type of an earlier variable of the context, just as a variable shadowed by a later one is renamed everywhere, so that the meaning of a displayed term doesn't depend on the order of the variables in the context.  This data records the names of the variables of that context (those used before we start displaying the term), and the names captured by variables of the term. *)
module Captures = struct
  type t = { context : string -> bool; mutable captured : string list }

  module R = Algaeff.Reader.Make (struct
    type nonrec t = t
  end)
end

let () =
  Captures.R.register_printer (function `Read -> Some "unhandled Unparse.Captures.read effect")

(* The name with which to display a constant whose name in scope is "name". *)
let constant_name : type n. n Names.t -> string list -> string list =
 fun vars name ->
  (* An identifier that could be a local variable, perhaps with a face, would be resolved as one, so it is captured if that variable is in scope. *)
  let captor =
    match name with
    | [ x ] -> Some x
    | [ x; face ] when Option.is_some (sface_of_string face) -> Some x
    | _ -> None in
  match captor with
  | Some x ->
      let captures = Captures.R.read () in
      if captures.context x then "_root_" :: name
      else if Names.bound vars x then (
        captures.captured <- x :: captures.captured;
        name)
      else name
  | None -> name

(* The variable of an implicit argument of a constructor that is omitted from a match pattern is invisible to the user, so it is displayed in the pattern (in braces) only if it is mentioned in the body of the branch, or if the user has asked to display implicit arguments.  To notice whether it is mentioned, while displaying the body we record the names of such variables in this table, with a flag that is set when the variable is displayed.  The names of variables in scope are distinct, so the name identifies the variable. *)
let hidden_pattern_vars : (string, bool ref) Hashtbl.t = Hashtbl.create 10

(* The name of a modality, as a spine of identifiers, or a placeholder for the identity. *)
let unparse_modality_name : type dom modality mode. (dom, modality, mode) Modality.t -> observation
    =
 fun modality ->
  Term
    (match Modality.name modality with
    | [] -> unlocated (Placeholder [])
    | m :: ms ->
        List.fold_left
          (fun fn m ->
            unlocated
              (App
                 {
                   fn;
                   arg = unlocated (Ident ([ m ], []));
                   left_ok = No.le_refl No.plus_omega;
                   right_ok = No.le_refl No.plus_omega;
                 }))
          (unlocated (Ident ([ m ], [])))
          ms)

(* The composite of a nest of keys applied to a term, from the source of the innermost to the target of the outermost, if their sources and targets match up as they should. *)
type any_cell = Any_cell : ('a, 'm, 'n, 'b) Modalcell.t -> any_cell

let rec key_composite : type mode a mu nu cod s.
    (mode, mu, nu, cod) Modalcell.t -> (mode, a, s) term -> any_cell option =
 fun outer body ->
  match body with
  | Key { tm; cell = inner; _ } -> (
      match Modality.factor (Modalcell.vtgt inner) (Modalcell.vsrc outer) with
      | Some (Factor (k, comp)) ->
          let (Wrap c) = Modalcell.vcomp_extending k comp outer inner in
          key_composite c tm
      | None -> None)
  | _ -> Some (Any_cell outer)

(* Whether to print a nest of keys, given the outermost and its body.  Elaboration would insert the identity, if the source and target of the composite are equal, and otherwise the unique cell between them, if there is one; if that is the composite, we can omit all the keys (or must print them, if the user has enabled 'display unique keys' and it isn't an identity), and otherwise we must print them. *)
let decide_keys : type mode a mu nu cod s.
    (mode, mu, nu, cod) Modalcell.t -> (mode, a, s) term -> [ `Print | `Omit ] =
 fun cell body ->
  match key_composite cell body with
  | None -> `Print
  | Some (Any_cell c) -> (
      match Modality.compare (Modalcell.vsrc c) (Modalcell.vtgt c) with
      | Eq -> if Modalcell.is_id c then `Omit else `Print
      | Neq -> (
          match Modalcell.find_unique (Modalcell.vsrc c) (Modalcell.vtgt c) with
          | Some (Unique u) -> (
              match Modalcell.compare u c with
              | Eq -> if Display.unique_keys () = `Hide then `Omit else `Print
              | Neq -> `Print)
          | None -> `Print))

(* The primary unparsing function.  Given the variable names, unparse a term into given tightness intervals. *)
let rec unparse : type mode n lt ls rt rs s.
    ?dots_at_end:bool ->
    n Names.t ->
    (mode, n, s) term ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun ?(dots_at_end = true) vars tm li ri ->
  match tm with
  | Var x ->
      let name = Names.lookup vars x in
      (match name with
      | x :: _ -> Option.iter (fun r -> r := true) (Hashtbl.find_opt hidden_pattern_vars x)
      | [] -> ());
      unlocated (Ident (name, []))
  | Const c -> (
      match Scope.Situation.unparse (`Constant c) with
      | Some { keys = _; notn = Wrap notn; pat_slots = []; val_args = []; inner_symbols } ->
          unparse_notation notn [] inner_symbols li ri
      | _ -> unlocated (Ident (constant_name vars (Scope.name_of c), [])))
  (* A solved unification metavariable is displayed as its solution. *)
  | Meta (v, kind, _) -> (
      match solved_unif v kind with
      | Some tm -> unparse vars tm li ri
      | None -> (
          (* A metavariable to which an alias in scope refers, such as the metavariable of a let-rec variable in a hole in the definition of one of its siblings, is displayed as the name of that alias, just as a variable let-bound to it would be. *)
          match Names.alias_name vars v with
          | Some x -> unlocated (Ident ([ x ], []))
          | None -> (
              (* A metavariable may be displayed as its definition, which lives in the same context (see displayed_metadef). *)
              match displayed_metadef v kind with
              | Some { tm = `Defined def; _ } ->
                  MetaDefs.while_unparsing v @@ fun () -> unparse vars def li ri
              | _ -> unparse_meta_name v kind)))
  (* The stuck value of a metavariable is unparsed as part of that metavariable's definition, so recursive occurrences of the metavariable are displayed by name, and the stuck match is marked as generative. *)
  | Stuck_meta (v, tm) -> MetaDefs.while_unparsing v @@ fun () -> unparse vars tm li ri
  (* A field projection's head has the same energy as the projection, and a potential one prints just like a kinetic one. *)
  | Field (_, Modal (fm, plus_lock, itm), fld, ins) -> (
      match Modality.compare_id fm with
      | Eq ->
          let Eq = plus_lock_id plus_lock in
          unparse_spine vars (`Field (itm, Field.to_string fld, show_ins ins)) Emp li ri
      | Neq ->
          (* A modal projection prints as "(inner :f| _) .fld", with the inner term unparsed in the context locked by the left adjoint. *)
          unparse_modal_field vars fm plus_lock itm (Field.to_string fld) (show_ins ins) li ri)
  | UU (mode, n) -> unparse_universe vars mode n !universes li ri
  | Inst (_, ty, tyargs) -> unparse_inst vars ty vars tyargs li ri
  | Pi { cods; _ } ->
      (* The relevant dimension of a pi-type for notation purposes is its outer (unfiltered) dimension, that of the codomains. *)
      let arr, notn =
        match D.compare_zero (CodCube.dim cods) with
        | Zero -> (`Arrow, arrow)
        | Pos _ -> (`DblArrow, dblarrow) in
      unparse_pis arr notn vars Emp tm li ri
  | App _ -> (
      match get_spine tm with
      | `App (fn, args) -> (
          (* The arguments of a notation are displayed as ordinary terms, even if they are implicit arguments of its head. *)
          let operand (Spine_arg (plus, x, _)) =
            unparser_of_spine_arg vars (Spine_arg (plus, x, `Explicit)) in
          match notation_of_spine operand fn args with
          | Some ({ notn = Wrap notn; inner_symbols; _ }, first, rest) -> (
              let rest = drop_inserted ~dots_at_end rest in
              match rest with
              | Emp -> unparse_notation notn first inner_symbols li ri
              | Snoc _ ->
                  unparse_spine ~notation:false vars
                    (`Unparser
                       (unparser_of_fn
                          {
                            unparse = (fun li ri -> unparse_notation notn first inner_symbols li ri);
                          }))
                    (Bwd.map (unparser_of_spine_arg vars) rest)
                    li ri)
          | None ->
              let args = drop_inserted ~dots_at_end args in
              unparse_spine ~notation:false vars (`Term fn)
                (Bwd.map (unparser_of_spine_arg vars) args)
                li ri)
      | `Field (head, fld, ins, args) ->
          unparse_spine vars
            (`Field (head, fld, ins))
            (Bwd.map (unparser_of_spine_arg vars) (drop_inserted ~dots_at_end args))
            li ri)
  (* A nontrivial key is treated by get_spine as an opaque head, which routes back to here; we handle it directly rather than through get_spine (which would loop). *)
  | Key { tm = body; cell; plus_tgt = Plus_with_locks (comp, _); plus_src } ->
      unparse_key vars body cell comp plus_src li ri
  | Act (_, tm, s, sort) ->
      (* An identity degeneracy is invisible, so whatever follows the action follows its body. *)
      let dots_at_end = dots_at_end || Option.is_none (is_id_deg s) in
      unparse_act ~sort vars
        (unparser_of_fn { unparse = (fun li ri -> unparse ~dots_at_end vars tm li ri) })
        s li ri
  | Let (x, Modal (modality, plus, tm), body) -> (
      let tm = unparse (Names.add_lock vars plus) tm No.Interval.entire No.Interval.entire in
      (* If a let-in doesn't fit in its interval, we have to parenthesize it. *)
      let x, vars = Names.add_cube D.zero vars (binder_name_of_option x) in
      let binding =
        match Modality.compare_id modality with
        | Eq -> Emp <: Term (unparse_var x) <: mktok Coloneq <: Term tm
        | Neq ->
            (* A modal let-binding "let x : modality | _ := tm in body" prints the modality
               that was used to lock the value, with the type left as a placeholder since
               it isn't stored in the core syntax. *)
            Emp
            <: Term (unparse_var x)
            <: mktok Colon
            <: unparse_modality_name modality
            <: mktok (Op "|")
            <: Term (unlocated (Placeholder []))
            <: mktok Coloneq
            <: Term tm in
      match No.Interval.contains ri No.minus_omega_plus_one with
      | Some right_ok ->
          let body = unparse vars body (interval_right letin) ri in
          unlocated
            (prefix ~notn:letin
               ~inner:(Multiple (wstok Let, binding, wstok In))
               ~last:body ~right_ok)
      | None ->
          let body = unparse vars body (interval_right letin) No.Interval.entire in
          let right_ok = No.minusomega_lt_minusomegaplusone in
          parenthesize
            (unlocated
               (prefix ~notn:letin
                  ~inner:(Multiple (wstok Let, binding, wstok In))
                  ~last:body ~right_ok)))
  (* If a let-only has no clauses to display, we display just its body, without its ascription, degenerated to the dimension of the let-only. *)
  | Letonly { termctx = Permute (_, ctx); env = tmenv; tm = body; ty; _ } when letonly_empty ctx ->
      let _, bodyvars = unparse_letonly_clauses vars ctx tmenv in
      unparse_letonly_body vars bodyvars body ty tmenv li ri
  (* An abbreviable let-only whose body is a non-bare metavariable (that is, a let-bound or a hole) arises from reading back a metavariable with a nontrivial environment.  With "display let ≔ names", it is displayed compactly by eliding its clauses, unless it is a solved unification metavariable, which is displayed as its solution. *)
  | Letonly { env = tmenv; tm = Meta (v, kind, _); abbreviable = true; _ }
    when (not (Meta.is_bare v)) && Display.lets () = `Names && Option.is_none (solved_unif v kind)
    -> (
      let inner =
        Multiple
          (dimtok Let (dim_term_env tmenv), Snoc (Snoc (Emp, mktok Only), mktok Omitted), wstok In)
      in
      match No.Interval.contains ri No.minus_omega_plus_one with
      | Some right_ok ->
          unlocated (prefix ~notn:letonly ~inner ~last:(unparse_meta_name v kind) ~right_ok)
      | None ->
          parenthesize
            (unlocated
               (prefix ~notn:letonly ~inner ~last:(unparse_meta_name v kind)
                  ~right_ok:No.minusomega_lt_minusomegaplusone)))
  (* Otherwise, we unparse and display all the binding clauses of a let-only.  But an abbreviable one whose body is displayed (such as the definition of a bare metavariable, or a stuck match) is displayed with "display let ≔ names" by only the names of the variables it binds, "let only x, y ≔ ⋯ in M", so that it's clear which variables in the body are bound by it, but without their types, values, or any locks or keys. *)
  | Letonly { termctx = Permute (_, ctx); env = tmenv; tm = body; ty; abbreviable } -> (
      (* A solved unification metavariable is always displayed as its value, so if the body is one, we display the values of the variables too. *)
      let names_only =
        abbreviable
        && Display.lets () = `Names
        &&
        match body with
        | Meta (v, kind, _) -> Option.is_none (solved_unif v kind)
        | _ -> true in
      (* The bound terms are unparsed in the ambient context, while the types and the body are unparsed in the context of only the bound variables. *)
      let binding, bodyvars = unparse_letonly_clauses ~names_only vars ctx tmenv in
      (* The body must synthesize, so if it wouldn't after unparsing, we ascribe it with its stored type. *)
      let unparse_body : type rt rs. (rt, rs) No.iinterval -> (_, _, rt, rs) parse located =
       fun ri ->
        if synths body then unparse bodyvars body (interval_right letonly) ri
        else
          let first = unparse bodyvars body No.Interval.entire (interval_left asc) in
          let last = unparse bodyvars ty (interval_right asc) No.Interval.entire in
          parenthesize
            (unlocated
               (infix ~notn:asc ~first
                  ~inner:(Single (wstok Colon))
                  ~last ~left_ok:(No.le_refl No.minus_omega) ~right_ok:(No.le_refl No.minus_omega)))
      in
      match (binding, No.Interval.contains ri No.minus_omega_plus_one) with
      (* If only locks or keys were elided, there are no variables to name, so we display just the body, degenerated to the dimension of the let-only. *)
      | Snoc (Emp, _), _ when names_only -> unparse_letonly_body vars bodyvars body ty tmenv li ri
      | _, Some right_ok ->
          let body = unparse_body ri in
          unlocated
            (prefix ~notn:letonly
               ~inner:(Multiple (dimtok Let (dim_term_env tmenv), binding, wstok In))
               ~last:body ~right_ok)
      | _, None ->
          let body = unparse_body No.Interval.entire in
          let right_ok = No.minusomega_lt_minusomegaplusone in
          parenthesize
            (unlocated
               (prefix ~notn:letonly
                  ~inner:(Multiple (dimtok Let (dim_term_env tmenv), binding, wstok In))
                  ~last:body ~right_ok)))
  | Lam (Variables (m, _, _), _, _, _, _) ->
      (* Modalities aren't printed on abstractions *)
      let cube =
        match D.compare m D.zero with
        | Eq -> `Normal
        | Neq -> `Cube in
      unparse_lam cube vars Emp tm li ri
  | Struct
      (type m et)
      ({ eta = Eta; fields; dim = _; energy = _ } : (mode, m, n, s, et) struct_args) ->
      unlocated
        (outfix ~notn:Postprocess.parens
           ~inner:
             (Multiple
                ( wstok LParen,
                  Bwd_extra.intersperse (mktok (Op ","))
                    (Bwd.fold_left
                       (fun acc
                            (Term.StructfieldAbwd.Entry
                               (type i)
                               ((fld, structfield) :
                                 i Field.t * (i, _ * (m * n * s * et)) Structfield.t)) ->
                         let (Lower (_adj, plus_lock, fldtm, lbl)) = structfield in
                         (* A modal field's value lives in the context locked by the right adjoint; unparse it there. *)
                         let fldvars = Names.add_lock vars plus_lock in
                         let fldtm = unparse fldvars fldtm No.Interval.entire No.Interval.entire in
                         Snoc
                           ( acc,
                             Term
                               (match lbl with
                               | `Labeled ->
                                   unlocated
                                     (infix ~notn:coloneq
                                        ~first:(unlocated (Ident ([ Field.to_string fld ], [])))
                                        ~inner:(Single (wstok Coloneq))
                                        ~last:fldtm ~left_ok:(No.le_refl No.minus_omega)
                                        ~right_ok:(No.le_refl No.minus_omega))
                               (* An unlabeled 1-tuple is currently unparsed as (_ := M). *)
                               | `Unlabeled when Bwd.length fields = 1 ->
                                   unlocated
                                     (infix ~notn:coloneq ~first:(unlocated (Placeholder []))
                                        ~inner:(Single (wstok Coloneq))
                                        ~last:fldtm ~left_ok:(No.le_refl No.minus_omega)
                                        ~right_ok:(No.le_refl No.minus_omega))
                               | `Unlabeled -> fldtm) ))
                       Emp fields),
                  wstok RParen )))
  | Constr (c, _, args) -> (
      (* TODO: This doesn't print the dimension.  This is correct since constructors don't have to (and in fact *can't* be) written with their dimension, but it could also be somewhat confusing, e.g. printing "refl (0:N)" yields just "0", and similarly "refl (nil. : List N)" yields "nil.". *)
      match unparse_numeral vars tm li ri with
      | Some res -> res
      | None -> (
          (* The modality isn't printed for constructor applications.  An implicit argument is hidden unless the user has asked to display implicit arguments, in which case we print its whole cube in braces.  Similarly, the boundary of an explicit argument is hidden, or printed in braces. *)
          let args =
            List.fold_left
              (fun s (Modal (_modality, plus, x), implicit) ->
                let s = ref s in
                CubeOf.miter
                  {
                    it =
                      (fun fa [ x ] ->
                        let arg i = s := Snoc (!s, Spine_arg (Left plus, x, i)) in
                        match (implicit, Display.implicits (), is_id_sface fa) with
                        | `Implicit, `Hide, Some _ -> arg `Hidden
                        | _, `Hide, None -> ()
                        | `Implicit, `Show, _ | `Explicit, `Show, None -> arg `Implicit
                        | `Explicit, _, Some _ -> arg `Explicit);
                  }
                  [ x ];
                !s)
              Emp args in
          (* The arguments of a notation are displayed as ordinary terms, even if they are implicit arguments of the constructor. *)
          let operand (Spine_arg (plus, x, _)) =
            unparser_of_spine_arg vars (Spine_arg (plus, x, `Explicit)) in
          match
            notation_of_constr
              ~droppable:(fun x -> spine_arg_kind x <> `Implicit)
              spine_arg_kind operand c args
          with
          | Some ({ notn = Wrap notn; inner_symbols; _ }, first) ->
              unparse_notation notn first inner_symbols li ri
          | None ->
              (* Since a constructor is always fully applied, its hidden implicit arguments are always inserted when re-parsing, so they can be omitted entirely. *)
              let args = Bwd.filter (fun (Spine_arg (_, _, i)) -> i <> `Hidden) args in
              unparse_spine ~notation:false vars (`Constr c)
                (Bwd.map (unparser_of_spine_arg vars) args)
                li ri))
  | Realize tm -> unparse vars tm li ri
  | Canonical c -> unparse_canonical vars c li ri
  | Struct { eta = Noeta; dim; fields; energy = _ } -> unparse_comatch vars dim fields li ri
  | Match { window = _; plus_lock; tm; dim; motive; branches; display = _ } ->
      unparse_match vars plus_lock tm dim motive branches li ri
  (* An Unshift lifts its body from the ambient context 'b into the context 'b degenerated by 'n dimensions; that degenerated names-context is exactly what Names.degenerate produces (the same operation used for higher codata fields and comatches). *)
  | Unshift (n, plusmap, tm) -> unparse (Names.degenerate n plusmap vars) tm li ri
  (* An Unact only changes the dimension/action, not which variables are in scope, so for display we can simply unparse its body. *)
  | Unact (_, tm) -> unparse vars tm li ri
  | Shift _ -> fatal (Unimplemented "unparsing shifts")
  (* A failed component can only be displayed in an error message of the command whose checking failed, and that message is then a consequence of the failure. *)
  | Failed _ -> fatal (Dependent "unparsing failed component")
  (* A subterm omitted from a term too large to display. *)
  | Overflow -> unparse_notation Postprocess.omitted [] (`Single Omitted) li ri

(* The unparser of a term: the master unparsing function, delayed, which can also peel off the abstractions at the front of the term. *)
and unparser_of_term : type mode n s. n Names.t -> (mode, n, s) term -> unparser =
 fun vars tm ->
  {
    implicitness = `Explicit;
    peel = peel_lams vars tm;
    unparse = (fun li ri -> unparse vars tm li ri);
  }

(* Peel off 0-dimensional abstractions over the given variables from a term, if it has them, each with the implicitness given for its variable.  This is how an argument of a notation that binds variables is recognized, so an abstraction with the wrong implicitness can't be peeled off, since re-parsing the notation would produce one with the right implicitness.  If the term has fewer abstractions and ~eta is set, eta-expand it to supply the rest. *)
and peel_lams : type mode n s.
    n Names.t ->
    (mode, n, s) term ->
    eta:bool ->
    binder_hint list ->
    (peeled list * unparser) option =
 fun vars tm ~eta hints ->
  match (hints, tm) with
  | [], _ -> Some ([], unparser_of_term vars tm)
  | { hint_implicit; _ } :: hints, Lam (boundvars, n, filter, i', body) when hint_implicit = i' -> (
      match D.compare_zero n with
      | Zero ->
          let anon =
            match top_variable boundvars with
            | `Anon _ -> true
            | `Named _ -> false in
          let modality = Modality.name (Modality.filter_modality filter) in
          let Variables (_, _, x), vars = Names.add vars boundvars in
          Option.map
            (fun (names, body) ->
              (Peeled { name = NICubeOf.find_top x; anon; modality } :: names, body))
            (peel_lams vars body ~eta hints)
      (* A higher-dimensional abstraction isn't a function of 0-dimensional variables, so it can't be eta-expanded into one either. *)
      | Pos _ -> None)
  (* An abstraction with the wrong implicitness isn't eta-expanded either. *)
  | _ :: _, Lam _ -> None
  | _ :: _, _ when eta -> Some (eta_peel vars tm hints)
  | _ :: _, _ -> None

(* Eta-expand a term over new variables named after the given hints, returning those variables and the delayed unparsing of the term applied to them, explicitly or implicitly according to the hints.  Since the term doesn't mention the new variables, we display the application in its original context, just adding the names of the new variables as arguments.  We choose those names to be fresh in the original context so that they don't capture any of its variables, and display the term with them hidden so that they don't capture any constants either. *)
and eta_peel : type mode n s.
    n Names.t -> (mode, n, s) term -> binder_hint list -> peeled list * unparser =
 fun vars tm hints ->
  let rec fresh : type b. b Names.t -> binder_hint list -> peeled list =
   fun vars -> function
     | [] -> []
     | { hint; hint_modality; _ } :: hints ->
         let name, vars = Names.add_cube D.zero vars (`Named hint) in
         Peeled { name; modality = hint_modality; anon = false } :: fresh vars hints in
  let peeled = fresh vars hints in
  let vars = Names.hide (List.map (fun (Peeled { name; _ }) -> name) peeled) vars in
  let extra =
    List.map2
      (fun (Peeled { name; _ }) { hint_implicit; _ } ->
        match hint_implicit with
        | `Explicit -> unparser_of_fn { unparse = (fun _ _ -> unparse_var name) }
        | `Implicit ->
            {
              implicitness = `Implicit;
              peel = no_peel;
              unparse = (fun _ _ -> braceize (unparse_var name));
            })
      peeled hints in
  (* As in displaying an application, hidden implicit arguments at the end of the spine of the term are omitted if they would be inserted, namely if the first new argument is explicit. *)
  let dots_at_end =
    match hints with
    | { hint_implicit = `Implicit; _ } :: _ -> true
    | _ -> false in
  let head, args =
    match get_spine tm with
    | `App (fn, args) ->
        (`Term fn, Bwd.map (unparser_of_spine_arg vars) (drop_inserted ~dots_at_end args))
    | `Field (head, fld, ins, args) ->
        ( `Field (head, fld, ins),
          Bwd.map (unparser_of_spine_arg vars) (drop_inserted ~dots_at_end args) ) in
  let args = Bwd.append args extra in
  (peeled, unparser_of_fn { unparse = (fun li ri -> unparse_spine vars head args li ri) })

(* The body of a let-only displayed without its clauses.  A let-only of positive dimension degenerates its body, so then we display the body acted on by the degeneracy from dimension zero, named according to the sort of its type. *)
and unparse_letonly_body : type mode n k b s lt ls rt rs.
    n Names.t ->
    b Names.t ->
    (mode, b, s) term ->
    (mode, b, kinetic) term ->
    (mode, n, k, b) env ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars bodyvars body ty tmenv li ri ->
  let body = unparser_of_fn { unparse = (fun li ri -> unparse bodyvars body li ri) } in
  unparse_act ~sort:(sort_of_type_term ty, `Other) vars body (deg_zero (dim_term_env tmenv)) li ri

(* Unparse the clauses of a let-only, walking its body context and its environment of bound terms together, and returning also the names of the body context.  The bound terms are unparsed in the ambient context, while each type is unparsed in the body context up to its variable.  The ambient context of the bound terms to the left of a lock or key is obtained by splitting off the locks it stripped, as for a key applied to a term. *)
and unparse_letonly_clauses : type mode n i k b.
    ?names_only:bool ->
    n Names.t ->
    (mode, i, b) ordered_termctx ->
    (mode, n, k, b) env ->
    observation Bwd.t * b Names.t =
 fun ?(names_only = false) vars ctx tmenv ->
  let acc, pending, names = unparse_letonly_clauses_pending ~names_only vars ctx tmenv in
  let acc =
    match (names_only, acc, pending) with
    (* With only names, there are no lock clauses, and the names are followed by "≔ ⋯" if there are any. *)
    | true, Snoc (Emp, _), _ -> acc
    | true, _, _ -> acc <: mktok Coloneq <: mktok Omitted
    | false, _, None -> acc
    | false, _, Some (Wrap modality) ->
        letonly_sep acc <: mktok Lock <: unparse_modality_name modality in
  (acc, names)

(* Adjacent locks are displayed as a single lock clause by their composite modality, so while walking the clauses we keep track of the composite of the locks seen since the last other clause, whose source is the mode at which the walk has arrived. *)
and unparse_letonly_clauses_pending : type mode n i k b.
    names_only:bool ->
    n Names.t ->
    (mode, i, b) ordered_termctx ->
    (mode, n, k, b) env ->
    observation Bwd.t * mode Modality.tgt_wrapped option * b Names.t =
 fun ~names_only vars ctx tmenv ->
  match (ctx, tmenv) with
  | Emp mode, Emp _ -> (Snoc (Emp, mktok Only), None, Names.empty mode)
  (* An alias has no checked variables, so it isn't substituted for.  (It was already substituted at typechecking time.) *)
  | Ext (ctx, { vars = Alias; _ }, _), _ ->
      unparse_letonly_clauses_pending ~names_only vars ctx tmenv
  | ( Ext (ctx, { bindings; plus_lock; filter = _; vis; vars = Vars }, _),
      Ext { env; values = Modal (modality, plus, tms); _ } ) ->
      let top = CubeOf.find_top bindings in
      (* The clauses to the left are followed by any pending lock clause, except that with only names, locks are omitted. *)
      let acc, names =
        if names_only then
          let acc, _, names = unparse_letonly_clauses_pending ~names_only vars ctx env in
          (acc, names)
        else unparse_letonly_clauses vars ctx env in
      let n = CubeOf.dim bindings in
      (* An invisible variable, which can occur in the context of a metavariable, is named from its hints. *)
      let name =
        match vis with
        | Vis { names = xs; _ } -> NICubeOf.find_top xs
        | Invis { hints; name = None } -> `Anon hints
        | Invis { hints = _; name = Some x } -> Variables.binder_name_of_option (Some x) in
      let x, names = Names.add_cube n names name in
      if names_only then
        let acc =
          match acc with
          | Snoc (Emp, _) -> acc
          | _ -> acc <: mktok (Op ",") in
        (acc <: Term (unparse_var x), None, names)
      else
        let ty =
          unparse (Names.add_lock names plus_lock) (uninst_letonly_type n top.ty) No.Interval.entire
            No.Interval.entire in
        let tm =
          unparse (Names.add_lock vars plus) (CubeOf.find_top tms) No.Interval.entire
            No.Interval.entire in
        let acc = letonly_sep acc <: Term (unparse_var x) <: mktok Colon in
        let acc =
          match Modality.compare_id modality with
          | Eq -> acc
          | Neq -> acc <: unparse_modality_name modality <: mktok (Op "|") in
        (acc <: Term ty <: mktok Coloneq <: Term tm, None, names)
  (* A weakening entry, which can occur in the context of a metavariable, contributes nothing. *)
  | Weaken (ctx, _), _ -> unparse_letonly_clauses_pending ~names_only vars ctx tmenv
  | Lock (ctx, cgen), Lock { env; gen; plus_tgt = Plus_with_locks (comp, _) } ->
      let Eq = Modality.Gen.tgt_uniq cgen gen in
      let acc, pending, names =
        unparse_letonly_clauses_pending ~names_only (Names.split vars comp) ctx env in
      let pending : mode Modality.tgt_wrapped option =
        match pending with
        | None -> Some (Wrap (Modality.of_gen gen))
        | Some (Wrap modality) -> Some (Wrap (Modality.suc modality gen)) in
      (acc, pending, Names.add_gen_lock names gen)
  | _, Prekey { env; cell; plus_src; plus_tgt = Plus_with_locks (comp, _) } ->
      let vars = Names.add_lock (Names.split vars comp) plus_src in
      if names_only then
        let acc, _, names = unparse_letonly_clauses_pending ~names_only vars ctx env in
        (acc, None, names)
      else
        let acc, names = unparse_letonly_clauses vars ctx env in
        (* A key is displayed as a sequence of key clauses, one for each piece of its vertical composite, innermost first.  An identity key is omitted, since without it the bound terms to its left would be checked in the same context except for some variables that they don't use. *)
        ( List.fold_left
            (fun acc parts ->
              letonly_sep acc <: mktok Keyword_key <: Term (unlocated (Ident (parts, []))))
            acc (Modalcell.name cell),
          None,
          names )

(* The first clause of a let-only directly follows "only", while the rest are preceded by "and". *)
and letonly_sep (acc : observation Bwd.t) : observation Bwd.t =
  match acc with
  | Snoc (Emp, _) -> acc
  | _ -> acc <: mktok And

(* The type of a cube variable of dimension n bound by a let-only, as stored in its context, is the type that was written, instantiated at the boundary of the variable.  To display the former, we remove those instantiation arguments, which were the last ones applied, and hence come first in the tube. *)
and uninst_letonly_type : type mode b n. n D.t -> (mode, b, kinetic) term -> (mode, b, kinetic) term
    =
 fun n ty ->
  match (D.compare_zero n, ty) with
  | Zero, _ -> ty
  | Pos _, Inst (energy, tm, args) -> (
      match (D.compare_zero (TubeOf.uninst args), D.factor (TubeOf.inst args) n) with
      | Zero, Some (Factor n_l) -> (
          let _, rest = TubeOf.split (D.zero_plus n) n_l args in
          match D.compare_zero (TubeOf.inst rest) with
          | Zero -> tm
          | Pos _ -> Inst (energy, tm, rest))
      | _ -> fatal (Anomaly "dimension mismatch in type of let-only cube variable"))
  | Pos _, _ -> fatal (Anomaly "uninstantiated type of let-only cube variable")

(* The unparser of an argument in an application spine: that of its term if it is explicit, while if it is implicit it is wrapped in braces and can't be peeled. *)
and unparser_of_spine_arg : type n. n Names.t -> (n, kinetic) spine_arg -> unparser =
 fun vars (Spine_arg (plus, tm, i)) ->
  let vars =
    match plus with
    | Left plus -> Names.add_lock vars plus
    | Right Eq -> vars in
  match i with
  | `Explicit -> unparser_of_term vars tm
  | `Implicit ->
      {
        implicitness = `Implicit;
        peel = no_peel;
        unparse =
          (fun _ _ ->
            let tm = unparse vars tm No.Interval.entire No.Interval.entire in
            braceize tm);
      }
  | `Hidden ->
      unparser_of_fn
        { unparse = (fun li ri -> unparse_notation Postprocess.dot [] (`Single Dot) li ri) }

(* Unparse a canonical type (a datatype or codatatype/record). *)
and unparse_canonical : type mode n lt ls rt rs.
    n Names.t ->
    (mode, n) Term.canonical ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars c li ri ->
  match c with
  | Data { indices; evaldim; constrs; recursive = _; tyfam = _; hints = _ } ->
      (* If the datatype has no indices and evaluation dimension zero, the output types of its constructors carry no information, so we omit them.  A positive evaluation dimension makes the constructors' types higher-dimensional, with the instantiation boundary of their outputs behaving like an index, so then we display them. *)
      let outputs =
        match (indices, D.compare_zero evaldim) with
        | Zero, Zero -> false
        | Suc _, _ | _, Pos _ -> true in
      unparse_data vars evaldim constrs ~outputs li ri
  | Codata { eta; evaldim; plusdim; fields; _ } ->
      (* The self-variable has the sum of the evaluation and intrinsic dimensions; the instances of a higher field are indexed by the evaluation dimension alone. *)
      unparse_codata vars eta evaldim (D.plus_out evaldim plusdim) fields li ri

(* Unparse a codatatype (Noeta, "codata [ x .fld : ty | ... ]") or record type (Eta).  A codatatype, or a higher-dimensional record type (whose field types may reference the self-variable directly, e.g. Gel), uses a single self-variable and the "self record" surface syntax with explicit field projections, which handles dependence of later field types on earlier ones.  A zero-dimensional record type uses the field-variable surface syntax "sig ( a : ty, ... )", exposing the (anonymous) self-variable's fields as named variables, so that field-projections of the self read back as field variables. *)
and unparse_codata : type mode m n a et lt ls rt rs.
    a Names.t ->
    (potential, et) eta ->
    m D.t ->
    n D.t ->
    (mode * a * m * n * et) Term.CodatafieldAbwd.t ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars eta evaldim selfdim fields _li _ri ->
  (* How the self-variable is exposed in a names-context: as a cube variable (self-variable syntax) or as its named fields (record syntax).  It is applied *after* the field's right-adjoint lock, since that is the order in which a field's type is checked. *)
  let module Self = struct
    type t = { ext : 'b 'k. 'b Names.t -> ('b, ('k, n) dim_entry) snoc Names.t }
  end in
  (* One displayed instance of a field: the field's adjunction, which the pattern displays as a locking annotation on the self-variable; the field's name; the field-application suffix of the instance (e.g. ".e" or ".1" for an instance of a higher field, empty for a lower one); and the instance's type, unparsed in a names-context built the way that type was checked -- the ambient context locked by the right adjoint (trivial for an ordinary non-modal field), extended by the self-variable however the caller exposes it, and then degenerated by the instance's remaining dimensions. *)
  let module Instance = struct
    type t = {
      self_var : string option;
      adj : mode Modalcell.any_adjunction;
      name : string;
      suffix : string list;
      ty : Self.t -> (No.minus_omega, No.nonstrict, No.minus_omega, No.nonstrict) parse located;
    }
  end in
  (* A lower field has exactly one instance.  A higher field has one for each partial bijection between the codatatype's evaluation dimension and the field's intrinsic dimension; for a codatatype as declared, whose evaluation dimension is zero, that is just the declaration form "x .fld.e…e", degenerated by the whole intrinsic dimension. *)
  let instances : Instance.t Bwd.t =
    Bwd.fold_left
      (fun acc
           (Term.CodatafieldAbwd.Entry
              (type i)
              ((fld, cf) : i Field.t * (i, mode * a * m * n * et) Term.Codatafield.t)) ->
        match cf with
        | Codatafield (self_var, adj, plus_lock, Lower tm) ->
            acc
            <: {
                 self_var;
                 Instance.adj = Any_adjunction adj;
                 name = Field.to_string fld;
                 suffix = [];
                 ty =
                   (fun self ->
                     unparse
                       (self.Self.ext (Names.add_lock vars plus_lock))
                       tm No.Interval.entire No.Interval.entire);
               }
        | Codatafield (self_var, adj, plus_lock, Higher (_, tys)) ->
            Seq.fold_left
              (fun acc (Pbij_between pbij) ->
                let (Term.FieldtypeFam.Fieldtype (plusmap, cty)) =
                  Term.FieldtypePbijmap.find pbij tys in
                acc
                <: {
                     self_var;
                     Instance.adj = Any_adjunction adj;
                     name = Field.to_string fld;
                     suffix = strings_of_pbij pbij;
                     ty =
                       (fun self ->
                         let snames = self.Self.ext (Names.add_lock vars plus_lock) in
                         (* We reconstruct the names of the degenerated variables with Names.degenerate, from the plus-map stored with the instance. *)
                         let dnames = Names.degenerate (remaining pbij) plusmap snames in
                         unparse dnames cty No.Interval.entire No.Interval.entire);
                   })
              acc
              (all_pbij_between evaldim (Field.dim fld)))
      Emp fields in
  (* A modal field can only be displayed with the self-variable syntax, since the field-variable syntax has nowhere to put the locking annotation. *)
  let has_modal_field =
    Bwd.fold_left
      (fun acc { Instance.adj = Any_adjunction adj; _ } ->
        acc
        ||
        match Modalcell.compare_adjunction_id adj with
        | Eq -> false
        | Neq -> true)
      false instances in
  (* Self-variable ("self record") rendering, with explicit field projections: used for codatatypes, and as a fallback for records whose field types reference the self-variable directly. *)
  let self_var_render () =
    let keyword, notn, ldelim, rdelim =
      match eta with
      | Noeta -> (Token.Codata, codata, mktok LBracket, wstok RBracket)
      | Eta -> (Token.Sig, record, mktok LParen, wstok RParen) in
    MetaDefs.with_gen @@ fun gen ->
    let inner, _ =
      Bwd.fold_left
        (fun (acc, tok) { self_var; Instance.adj = Any_adjunction adj; name; suffix; ty } ->
          let self_hints = Option.fold self_var ~some:(fun x -> `Named x) ~none:(`Anon no_hints) in
          let x, _ = Names.add_cube selfdim vars self_hints in
          let self = { Self.ext = (fun v -> snd (Names.add_cube selfdim v self_hints)) } in
          let pat = unparse_field_decl x adj name suffix in
          ( acc <@ tok <: Term pat <: mktok Colon <: Term (ty self),
            match tok with
            | [] -> [ mktok (Op ",") ]
            | _ :: _ -> tok ))
        ( gen <: ldelim,
          match eta with
          | Noeta -> [ mktok (Op "|") ]
          | Eta -> [] )
        instances in
    unlocated (outfix ~notn ~inner:(Multiple (dimtok keyword evaldim, inner, rdelim))) in
  match (eta, has_modal_field) with
  | Noeta, _ | Eta, true -> self_var_render ()
  | Eta, false -> (
      (* Try the field-variable syntax "sig (a : ..., b : a → ..., ...)", exposing the anonymous self-variable's fields as named variables.  We fall back to the self-variable syntax if a field name clashes with a name already in scope (add_fields returns None), or if a field type references the self-variable other than via a field projection ("Names.lookup" reports the Self_used bug, which we catch). *)
      Reporter.try_with ~fatal:(fun d ->
          match d.message with
          | Self_used -> self_var_render ()
          | _ -> fatal_diagnostic d)
      @@ fun () ->
      let field_names =
        Bwd.fold_left (fun acc { Instance.name; _ } -> acc @ [ name ]) [] instances in
      match Names.add_fields selfdim vars field_names with
      | None -> self_var_render ()
      | Some (_, var_names) ->
          (* This path is taken only when no field is modal, so every lock is trivial and re-adding the fields after one gives the same names. *)
          let self =
            {
              Self.ext =
                (fun v ->
                  fst (Names.add_fields selfdim v field_names <|> Anomaly "field name clash"));
            } in
          MetaDefs.with_gen @@ fun gen ->
          let inner, _, _ =
            Bwd.fold_left
              (fun (acc, first, var_names) { Instance.ty; _ } ->
                let var_name, var_names =
                  match var_names with
                  | v :: vs -> (v, vs)
                  | [] -> ("", []) in
                let pat = unlocated (Ident ([ var_name ], [])) in
                ( (if first then acc else acc <: mktok (Op ","))
                  <: Term pat
                  <: mktok Colon
                  <: Term (ty self),
                  false,
                  var_names ))
              (gen <: mktok LParen, true, var_names)
              instances in
          unlocated
            (outfix ~notn:record ~inner:(Multiple (dimtok Sig evaldim, inner, wstok RParen))))

(* Assemble the display of a constructor "constr. (x:A) ...", optionally ascribed by an output type "constr. (x:A) ... : OUT". *)
and unparse_constr_display : type lt ls rt rs.
    Constr.t ->
    unparser Bwd.t ->
    unparser option ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun c argunps output li ri ->
  let head = unparser_of_fn { unparse = (fun _ _ -> unlocated (Constr (Constr.to_string c, []))) } in
  match output with
  | None -> unparse_spine Names.empty_unknown (`Unparser head) argunps li ri
  | Some output -> (
      let first =
        unparse_spine Names.empty_unknown (`Unparser head) argunps li (interval_left asc) in
      let last = output.unparse (interval_right asc) ri in
      match (No.Interval.contains li No.minus_omega, No.Interval.contains ri No.minus_omega) with
      | Some left_ok, Some right_ok ->
          unlocated (infix ~notn:asc ~first ~inner:(Single (wstok Colon)) ~last ~left_ok ~right_ok)
      | _ -> fatal (Anomaly "impossible interval unparsing datatype constructor"))

(* Unparse a datatype "data [ | constr. (x : A) : ... | ... ]" from a term-level datatype. *)
and unparse_data : type mode a m lt ls rt rs.
    a Names.t ->
    m D.t ->
    (Constr.t, (mode, a, kinetic) term) Abwd.t ->
    outputs:bool ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars evaldim constrs ~outputs _li _ri ->
  MetaDefs.with_gen @@ fun gen ->
  let inner =
    Bwd.fold_left
      (fun acc (c, ty) ->
        let cterm =
          unparse_dataconstr vars c ty ~output:outputs No.Interval.entire No.Interval.entire in
        acc <: mktok (Op "|") <: Term cterm)
      (gen <: mktok LBracket)
      constrs in
  unlocated (outfix ~notn:data ~inner:(Multiple (dimtok Data evaldim, inner, wstok RBracket)))

(* Display a constructor from its stored function-type: its arguments as pi-domains, "constr. (x : A) (y : B) : D …", with the output type after the colon if ~output is true.  Otherwise (as is the case for a zero-dimensional datatype with no indices, where the output can only be the datatype itself) it displays without an ascription, as "constr. (x : A)".  Each domain displays exactly as the domain of a dependent pi-type does. *)
and unparse_dataconstr : type mode a lt ls rt rs.
    a Names.t ->
    Constr.t ->
    (mode, a, kinetic) term ->
    output:bool ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars c ty ~output:show_output li ri ->
  let rec go : type b.
      b Names.t -> unparser Bwd.t -> (mode, b, kinetic) term -> (lt, ls, rt, rs) parse located =
   fun vars accum tm ->
    match tm with
    | Pi { x; filter; implicit; doms = Modal (modality, plus, doms); cods } -> (
        match D.compare_zero (CodCube.dim cods) with
        | Pos _ -> output vars accum tm
        | Zero ->
            let Eq = Modality.filter_uniq filter (Modality.filter_zero modality) in
            let (Cod (cfilter, cod)) = CodCube.find_top cods in
            let Eq = Modality.filter_uniq cfilter (Modality.filter_zero modality) in
            let Variables (_, _, xs), newvars =
              Names.add vars (singleton_variables D.zero (top_variable x)) in
            go newvars
              (Snoc
                 ( accum,
                   unparser_of_fn
                     {
                       unparse =
                         (fun _ _ ->
                           unparse_pi_dom ~implicit:(implicit = `Implicit) (NICubeOf.find_top xs)
                             (Modality.name modality)
                             (unparse (Names.add_lock vars plus) (CubeOf.find_top doms)
                                No.Interval.entire No.Interval.entire));
                     } ))
              cod)
    | _ -> output vars accum tm
  and output : type b.
      b Names.t -> unparser Bwd.t -> (mode, b, kinetic) term -> (lt, ls, rt, rs) parse located =
   fun vars accum tm ->
    let output =
      if show_output then Some (unparser_of_fn { unparse = (fun li ri -> unparse vars tm li ri) })
      else None in
    unparse_constr_display c accum output li ri in
  go vars Emp ty

(* Unparse a match "match tm [ | constr. x ... |-> body | ... ]", or "match tm return x ... |-> M [ ... ]" if it stores a dependent motive.  *)
and unparse_match : type mode window dom n aw m lt ls rt rs.
    n Names.t ->
    (n, mode, window, dom, aw) plus_lock ->
    (dom, aw, kinetic) term ->
    m D.t ->
    (mode, n) match_motive ->
    (mode, n, m) Term.branch Constr.Map.t ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars plus_lock tm dim motive branches _li _ri ->
  (* The discriminee lives in the context locked by the window modality. *)
  let disc = unparse (Names.add_lock vars plus_lock) tm No.Interval.entire No.Interval.entire in
  let window = plus_lock_modality plus_lock in
  let disc =
    match Modality.compare_id window with
    | Eq -> disc
    | Neq -> unparse_modal_ascription disc window in
  (* An explicit motive is displayed in a "return" clause, which is the explicit match notation; it is an abstraction over the datatype's indices, the boundary of the discriminee, and the discriminee itself, so it unparses in the ambient context.  A match without one is displayed as an implicit match. *)
  MetaDefs.with_gen @@ fun gen ->
  let notn, start =
    match motive with
    | `Explicit motive ->
        let umotive = unparse vars motive No.Interval.entire No.Interval.entire in
        (explicit_mtch, gen <: Term disc <: mktok Return <: Term umotive <: mktok LBracket)
    | `Implicit | `Nondep -> (implicit_mtch, gen <: Term disc <: mktok LBracket) in
  let ubranches =
    Constr.Map.fold
      (fun c br acc ->
        match br with
        | Term.Branch { annotate; comp; perm; tm = body } ->
            (* Extend the name context by the branch's pattern variables (named via the stored "annotate" witness), then permute it to the body's context. *)
            let abvars, xs = Names.add_match_vars vars annotate comp in
            let bodyvars = Names.permute perm abvars in
            (* We display the body first, watching for mentions of the variables of omitted implicit arguments. *)
            let watched =
              match Display.implicits () with
              | `Show -> []
              | `Hide ->
                  List.filter_map
                    (function
                      | Names.Hidden_var x ->
                          let r = ref false in
                          Hashtbl.add hidden_pattern_vars x r;
                          Some (x, r)
                      | _ -> None)
                    xs in
            let ubody =
              Fun.protect
                ~finally:(fun () ->
                  List.iter (fun (x, _) -> Hashtbl.remove hidden_pattern_vars x) watched)
                (fun () -> unparse bodyvars body No.Interval.entire No.Interval.entire) in
            let shown x =
              match List.assoc_opt x watched with
              | Some r -> !r
              | None -> true in
            let args = List.fold_left (unparse_pattern_var ~shown) Emp xs in
            (* A notation for the constructor matches the pattern variables according to their implicitness, as for a term, and displays them without braces. *)
            let pat =
              (* A pattern variable can be omitted by a placeholder in the notation only if it is hidden, since it might be used in the body. *)
              match notation_of_constr ~droppable:(fun (_, i) -> i = `Hidden) snd fst c args with
              | Some ({ notn = Wrap notn; inner_symbols; _ }, first) ->
                  unparse_notation notn first inner_symbols No.Interval.entire No.Interval.entire
              | None ->
                  (* A hidden implicit argument is omitted, unless the next argument that isn't hidden is in braces, in which case it has to be skipped explicitly with a dot so that re-parsing doesn't give that argument to it. *)
                  let dot =
                    unparser_of_fn
                      {
                        unparse =
                          (fun li ri -> unparse_notation Postprocess.dot [] (`Single Dot) li ri);
                      } in
                  let args, _ =
                    Bwd.fold_right
                      (fun (x, i) (acc, next_braced) ->
                        match i with
                        | `Explicit -> (x :: acc, false)
                        | `Implicit ->
                            ( unparser_of_fn
                                {
                                  unparse =
                                    (fun _ _ ->
                                      braceize (x.unparse No.Interval.entire No.Interval.entire));
                                }
                              :: acc,
                              true )
                        | `Hidden -> if next_braced then (dot :: acc, true) else (acc, false))
                      args ([], false) in
                  let args = Bwd.of_list args in
                  unparse_spine ~notation:false vars (`Constr c) args No.Interval.entire
                    No.Interval.entire in
            let is_cube = function
              | Names.Cube_var _ | Names.Implicit_var _ -> true
              | Names.Hidden_var x -> shown x
              | Names.Boundary_var _ -> false in
            let is_boundary = function
              | Names.Boundary_var _ -> true
              | _ -> false in
            acc <: (pat, ubody, List.exists is_cube xs, List.exists is_boundary xs)
        (* A failed branch can only be displayed in an error message of the command whose checking failed.  We don't have names for its pattern variables, so we just omit it. *)
        | Term.Failed_branch -> acc)
      branches Emp in
  (* A higher-dimensional match displays with the cube abstraction ⤇, unless some of its pattern variables were given explicit boundaries and none of them are cube variables, in which case it displays with the ordinary abstraction ↦.  (A branch with no pattern variables at all, such as that of a constant constructor, says nothing about which of these to use, so it follows the other branches.) *)
  let mapsto =
    match D.compare_zero dim with
    | Zero -> Token.Mapsto
    | Pos _ ->
        if
          Bwd.exists (fun (_, _, _, boundary) -> boundary) ubranches
          && not (Bwd.exists (fun (_, _, cube, _) -> cube) ubranches)
        then Token.Mapsto
        else Token.DblMapsto in
  let inner =
    Bwd.fold_left
      (fun acc (pat, ubody, _, _) ->
        acc <: mktok (Op "|") <: Term pat <: mktok mapsto <: Term ubody)
      start ubranches in
  unlocated (outfix ~notn ~inner:(Multiple (wstok Match, inner, wstok RBracket)))

(* Add the pattern variables bound by one argument of a constructor in a match branch to the argument spine of the pattern.  A cube variable is a single explicit argument, while an explicit boundary is one argument for each face, with the strict faces in braces and the top face explicit (or also in braces, if the argument is implicit), exactly as in a non-cube abstraction.  The variable of an implicit argument is in braces, and is omitted if it is hidden and not shown. *)
and unparse_pattern_var :
    shown:(string -> bool) ->
    (unparser * [ `Explicit | `Implicit | `Hidden ]) Bwd.t ->
    Names.pattern_var ->
    (unparser * [ `Explicit | `Implicit | `Hidden ]) Bwd.t =
 fun ~shown args -> function
  | Cube_var x -> Snoc (args, (unparser_of_fn { unparse = (fun _ _ -> unparse_var x) }, `Explicit))
  (* An implicit argument is a cube variable in braces, or omitted if it is hidden. *)
  | Implicit_var x ->
      Snoc (args, (unparser_of_fn { unparse = (fun _ _ -> unparse_var x) }, `Implicit))
  | Hidden_var x ->
      Snoc
        ( args,
          ( unparser_of_fn { unparse = (fun _ _ -> unparse_var x) },
            if shown x then `Implicit else `Hidden ) )
  | Boundary_var (implicit, Variables (_, _, xs)) ->
      let module Fold = NICubeOf.Traverse (struct
        type 'acc t = (unparser * [ `Explicit | `Implicit | `Hidden ]) Bwd.t
      end) in
      let folder : type left k m.
          (k, m) sface ->
          (unparser * [ `Explicit | `Implicit | `Hidden ]) Bwd.t ->
          (left, k, string) NFamOf.t ->
          (left, k, unit) NFamOf.t * (unparser * [ `Explicit | `Implicit | `Hidden ]) Bwd.t =
       fun s acc (NFamOf x) ->
        let arg =
          ( unparser_of_fn { unparse = (fun _ _ -> unparse_var x) },
            match (is_id_sface s, implicit) with
            | Some _, `Explicit -> `Explicit
            | _ -> `Implicit ) in
        (NFamOf (), Snoc (acc, arg)) in
      snd (Fold.fold_map_left { foldmap = (fun s acc x -> folder s acc x) } args xs)

(* Unparse a comatch "[ .fld |-> body | ... ]".  An empty comatch prints with the empty (co)match notation. *)
and unparse_comatch : type mode n a s et lt ls rt rs.
    a Names.t ->
    n D.t ->
    (mode * (n * a * s * et)) Term.StructfieldAbwd.t ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars dim fields _li _ri ->
  (* Render the instances of a higher field: one per partial bijection between the comatch's dimension and the field's intrinsic dimension, exactly as the codatatype declaration lists them.  Each body was read back in a context degenerated by the partial bijection's remaining dimensions, recorded by the plus-map stored alongside it, so we degenerate the names to match before unparsing it (cf. the codata-declaration display). *)
  let higher_fields : type i g gmode ag.
      observation Bwd.t ->
      i Field.t ->
      (a, mode, g, gmode, ag) plus_lock ->
      (n, i, gmode * ag) Term.PlusPbijmap.t ->
      observation Bwd.t =
   fun acc fld plus_lock pbijmap ->
    (* Each field body lives behind the lock by the right adjoint (trivial for a non-modal field), so we expose that lock in the names-context before degenerating and unparsing. *)
    let lockedvars = Names.add_lock vars plus_lock in
    Seq.fold_left
      (fun acc (Pbij_between (pbij : (n, i, _) pbij)) ->
        match Term.PlusPbijmap.find pbij pbijmap with
        | None -> acc
        | Some (Term.PlusFam.PlusFam (plusmap, body)) ->
            let dnames = Names.degenerate (remaining pbij) plusmap lockedvars in
            let pat = unlocated (Field (Field.to_string fld, strings_of_pbij pbij, [])) in
            let ubody = unparse dnames body No.Interval.entire No.Interval.entire in
            acc <: mktok (Op "|") <: Term pat <: mktok Mapsto <: Term ubody)
      acc
      (all_pbij_between dim (Field.dim fld)) in
  MetaDefs.with_gen @@ fun attr ->
  match fields with
  | Emp ->
      unlocated
        (outfix ~notn:empty_co_match ~inner:(Multiple (wstok LBracket, attr, wstok RBracket)))
  | _ ->
      let inner =
        Bwd.fold_left
          (fun acc
               (Term.StructfieldAbwd.Entry
                  (type i)
                  ((fld, sf) : i Field.t * (i, mode * (n * a * s * et)) Term.Structfield.t)) ->
            match sf with
            | Term.Structfield.Lower (_, plus_lock, tm, _) ->
                let pat = unlocated (Field (Field.to_string fld, [], [])) in
                let ubody =
                  unparse (Names.add_lock vars plus_lock) tm No.Interval.entire No.Interval.entire
                in
                acc <: mktok (Op "|") <: Term pat <: mktok Mapsto <: Term ubody
            | Term.Structfield.Higher (_, plus_lock, pbijmap) ->
                higher_fields acc fld plus_lock pbijmap
            | Term.Structfield.LazyHigher (_, plus_lock, pbijmap) ->
                higher_fields acc fld plus_lock (Lazy.force pbijmap))
          attr fields in
      unlocated (outfix ~notn:comatch ~inner:(Multiple (wstok LBracket, inner, wstok RBracket)))

(* Unparse a spine with its arguments whose head could be many things: an as-yet-not-unparsed term, a constructor, a field projection, a degeneracy, or a general delayed unparsing.  The flag ~more indicates that the spine will be applied to more arguments, so that its right edge faces a juxtaposition (see word_like_notation). *)
and unparse_spine : type mode n lt ls rt rs s.
    ?more:bool ->
    ?notation:bool ->
    n Names.t ->
    [ `Term of (mode, n, s) term
    | `Constr of Constr.t
    | `Field of (mode, n, s) term * string * int list
    | `Degen of string
    | `Unparser of unparser ] ->
    unparser Bwd.t ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun ?(more = false) ?(notation = true) vars head args li ri ->
  (* A head whose right edge faces a juxtaposition, and an argument whose left edge does (or whose right edge does, if it is followed by more arguments), are parenthesized if that edge is word-like. *)
  let head_parens tm = if more && word_like_notation `Right tm then parenthesize tm else tm in
  let arg_parens ?(more = more) tm =
    if word_like_notation `Left tm || (more && word_like_notation `Right tm) then parenthesize tm
    else tm in
  (* First we check whether the head is a term with an associated notation, and if so whether it is applied to enough arguments to instantiate that notation. *)
  match if notation then get_notation head args else None with
  (* If it's applied to exactly the right number of arguments, we unparse it as that notation. *)
  | Some (Wrap notn, args, inner_symbols, Emp) ->
      head_parens (unparse_notation notn args inner_symbols li ri)
  (* Otherwise, the unparsed notation has to be applied to the rest of the arguments as a spine. *)
  | Some (Wrap notn, args, inner_symbols, (Snoc _ as rest)) ->
      unparse_spine ~more vars
        (`Unparser
           (unparser_of_fn
              { unparse = (fun li ri -> unparse_notation notn args inner_symbols li ri) }))
        rest li ri
  (* If not, we proceed to unparse it as an application spine, recursively. *)
  | None -> (
      match args with
      | Emp ->
          head_parens
            (match head with
            | `Term tm -> unparse vars tm li ri
            | `Constr c -> unlocated (Constr (Constr.to_string c, []))
            | `Field (tm, fld, ins) -> unparse_field vars tm fld ins li ri
            | `Degen s -> unlocated (Ident ([ s ], []))
            | `Unparser tm -> tm.unparse li ri)
      | Snoc (args, arg) -> (
          (* As before, if the application doesn't fit in its tightness interval, we have to parenthesize it. *)
          match (No.Interval.contains li No.plus_omega, No.Interval.contains ri No.plus_omega) with
          | Some left_ok, Some right_ok ->
              let fn =
                unparse_spine ~more:true ~notation vars head args li No.Interval.plus_omega_only
              in
              let arg = arg_parens (arg.unparse No.Interval.empty ri) in
              (* We parenthesize the argument if the style dictates and it doesn't already have parentheses. *)
              let arg =
                match Display.argstyle () with
                | `Spaces -> arg
                | `Parens -> parenthesize_maybe arg in
              unlocated (App { fn; arg; left_ok; right_ok })
          | _ ->
              let fn =
                unparse_spine ~more:true ~notation vars head args No.Interval.plus_omega_only
                  No.Interval.plus_omega_only in
              (* Since the whole application is parenthesized, the right edge of its last argument doesn't face a juxtaposition. *)
              let arg =
                arg_parens ~more:false (arg.unparse No.Interval.empty No.Interval.plus_omega_only)
              in
              let arg =
                match Display.argstyle () with
                | `Spaces -> arg
                | `Parens -> parenthesize_maybe arg in
              let left_ok = No.le_refl No.plus_omega in
              let right_ok = No.le_refl No.plus_omega in
              parenthesize (unlocated (App { fn; arg; left_ok; right_ok }))))

(* Print a modal field projection "(inner :f| _) .fld", where the term being projected lives in the context locked by the left adjoint f. *)
and unparse_modal_field : type mode dom f n am lt ls rt rs s.
    n Names.t ->
    (dom, f, mode) Modality.t ->
    (n, mode, f, dom, am) plus_lock ->
    (dom, am, s) term ->
    string ->
    int list ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars fm plus_lock itm fld ins li ri ->
  let lvars = Names.add_lock vars plus_lock in
  let inner = unparse ~dots_at_end:false lvars itm No.Interval.entire No.Interval.entire in
  (* Thunks, so that each use below is polymorphic in the surrounding tightness interval. *)
  let asc () = unparse_modal_ascription inner fm in
  let arg () = unlocated (Field (fld, List.map string_of_int ins, [])) in
  match (No.Interval.contains li No.plus_omega, No.Interval.contains ri No.plus_omega) with
  | Some left_ok, Some right_ok -> unlocated (App { fn = asc (); arg = arg (); left_ok; right_ok })
  | _ ->
      let left_ok = No.le_refl No.plus_omega in
      let right_ok = No.le_refl No.plus_omega in
      parenthesize (unlocated (App { fn = asc (); arg = arg (); left_ok; right_ok }))

and unparse_field : type mode n lt ls rt rs s.
    n Names.t ->
    (mode, n, s) term ->
    string ->
    int list ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars tm fld ins li ri ->
  match unparse_field_var vars tm fld with
  | Some res -> res
  | None -> (
      match (No.Interval.contains li No.plus_omega, No.Interval.contains ri No.plus_omega) with
      (* A field projection inserts the implicit arguments of what it projects from, so they don't need dots. *)
      | Some left_ok, Some right_ok ->
          let fn = unparse ~dots_at_end:false vars tm li No.Interval.plus_omega_only in
          let arg = unlocated (Field (fld, List.map string_of_int ins, [])) in
          unlocated (App { fn; arg; left_ok; right_ok })
      | _ ->
          let fn =
            unparse ~dots_at_end:false vars tm No.Interval.plus_omega_only
              No.Interval.plus_omega_only in
          let arg = unlocated (Field (fld, List.map string_of_int ins, [])) in
          let left_ok = No.le_refl No.plus_omega in
          let right_ok = No.le_refl No.plus_omega in
          parenthesize (unlocated (App { fn; arg; left_ok; right_ok })))

(* A projection of a field from a self-variable whose fields are visible as field variables (see Names.add_fields) is displayed as that field variable.  Any degeneracy or key on the field variable is outside the projection, since that is how both the elaborator and readback (see Readback.readback_head) produce them. *)
and unparse_field_var : type mode n lt ls rt rs s.
    n Names.t -> (mode, n, s) term -> string -> (lt, ls, rt, rs) parse located option =
 fun vars tm fld ->
  match tm with
  | Var x -> (
      match Names.lookup_field vars x fld with
      (* If the field got used up by the lookup, we just return the variable. *)
      | Some name -> Some (unlocated (Ident (name, [])))
      (* If the field is still leftover after the lookup, we unparse it as a field. *)
      | None -> None)
  | _ -> None

(* Unparse a key operation applied postfix to a synthesizing term.  The body is unparsed in the context locked by the key's source, obtained from the ambient names by splitting off the target locks ('comp') and re-adding the source lock ('plus_src').  Since elaboration inserts a key on a variable after stripping off any keys applied to it explicitly, we decide whether to print a whole nest of keys at once, by its composite (see decide_keys): if elaboration would insert the composite itself, we omit all of them, and otherwise we print all of them except the identities.  This decision is made at the outermost key and passed to the others.  To print a key, we ask the mode theory for a normal form of the cell, as a vertical composite (outer list) of horizontal composites / whiskerings (inner list), and emit one syntactic key application "#a.b.c" for each entry of the vertical composite. *)
and unparse_key : type mode n am mu nu cod b c lt ls rt rs s.
    ?decided:[ `Print | `Omit ] ->
    n Names.t ->
    (mode, am, s) term ->
    (mode, mu, nu, cod) Modalcell.t ->
    (mode, c, cod, b, unit, n) Tctx.comp ->
    (b, cod, mu, mode, am) plus_lock ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun ?decided vars body cell comp plus_src li ri ->
  let vars = Names.add_lock (Names.split vars comp) plus_src in
  let decided =
    match decided with
    | Some decided -> decided
    | None -> decide_keys cell body in
  if Modalcell.is_id cell then unparse_key_body ~decided vars body li ri
  else
    match decided with
    | `Omit -> unparse_key_body ~decided vars body li ri
    | `Print -> unparse_keys ~decided vars body (Bwd.of_list (Modalcell.name cell)) li ri

(* The body of a key, which may be another key in the same nest. *)
and unparse_key_body : type mode n lt ls rt rs s.
    decided:[ `Print | `Omit ] ->
    n Names.t ->
    (mode, n, s) term ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun ~decided vars body li ri ->
  match body with
  | Key { tm; cell; plus_tgt = Plus_with_locks (comp, _); plus_src } ->
      unparse_key ~decided vars tm cell comp plus_src li ri
  | _ -> unparse vars body li ri

(* Apply a sequence of syntactic key applications (the vertical composite, innermost first) to an unparsed body, as a postfix application spine at tightness +ω, mirroring the argument-application logic of unparse_spine. *)
and unparse_keys : type mode n lt ls rt rs s.
    decided:[ `Print | `Omit ] ->
    n Names.t ->
    (mode, n, s) term ->
    string list Bwd.t ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun ~decided vars body keys li ri ->
  match keys with
  | Emp -> unparse_key_body ~decided vars body li ri
  | Snoc (keys, parts) -> (
      match (No.Interval.contains li No.plus_omega, No.Interval.contains ri No.plus_omega) with
      | Some left_ok, Some right_ok ->
          let fn = unparse_keys ~decided vars body keys li No.Interval.plus_omega_only in
          (* The type annotation resolves the constructor to the parse-tree Key rather than the identically-named Builtins.Key that shadows it here. *)
          let key_node : (No.plus_omega, No.strict, rt, rs) parse = Key (unlocated parts, []) in
          let arg = unlocated key_node in
          unlocated (App { fn; arg; left_ok; right_ok })
      | _ ->
          let fn =
            unparse_keys ~decided vars body keys No.Interval.plus_omega_only
              No.Interval.plus_omega_only in
          let key_node : (No.plus_omega, No.strict, No.plus_omega, No.nonstrict) parse =
            Key (unlocated parts, []) in
          let arg = unlocated key_node in
          let left_ok = No.le_refl No.plus_omega in
          let right_ok = No.le_refl No.plus_omega in
          parenthesize (unlocated (App { fn; arg; left_ok; right_ok })))

and unparse_universe : type mode n k lt ls rt rs.
    n Names.t ->
    mode Mode.t ->
    k D.t ->
    (string * Mode.wrapped * (closed, No.plus_omega, closed) notation) list ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars mode n uus li ri ->
  match uus with
  | [] -> fatal (Anomaly ("universe not found for mode" ^ Mode.name mode))
  | (name, Wrap umode, universe) :: uus -> (
      match Mode.compare mode umode with
      | Eq ->
          unparse_act ~sort:(`Type, `Canonical) vars
            (unparser_of_fn
               {
                 unparse =
                   (fun _ _ ->
                     unlocated (outfix ~notn:universe ~inner:(Single (wstok (Ident [ name ])))));
               })
            (deg_zero n) li ri
      | Neq -> unparse_universe vars mode n uus li ri)

(* For unparsing an iterated abstraction, we group together the fully-normal variables and at-least-partially-cube variables, since they have different notations.  There is no notation for partially-cube variables, so we make them fully cube.  We recursively descend through the structure of the term, storing in 'cube' which kind of variable we are picking up and continuing until we find either a non-abstraction or an abstraction of the wrong type.  *)
and unparse_lam : type mode n lt ls rt rs s.
    [ `Cube | `Normal ] ->
    n Names.t ->
    (string * [ `Explicit | `Implicit ]) Bwd.t ->
    (mode, n, s) term ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun cube vars xs body li ri ->
  (* Modalities are not printed in abstractions *)
  match body with
  | Lam ((Variables (m, _, _) as boundvars), _, _filter, lam_implicit, inner) -> (
      match (cube, D.compare m D.zero) with
      | `Normal, Eq | `Cube, Neq ->
          let Variables (_, _, x), vars = Names.add vars boundvars in
          let module Fold = NICubeOf.Traverse (struct
            type 'acc t = (string * [ `Explicit | `Implicit ]) Bwd.t
          end) in
          (* Apparently we need to define the folding function explicitly with a type to make it come out sufficiently polymorphic. *)
          let folder : type left k m.
              (k, m) sface ->
              (string * [ `Explicit | `Implicit ]) Bwd.t ->
              (left, k, string) NFamOf.t ->
              (left, k, unit) NFamOf.t * (string * [ `Explicit | `Implicit ]) Bwd.t =
           fun s acc (NFamOf x) ->
            (* The boundary variables are always in braces, and so is the top one if the abstraction is implicit. *)
            let implicit =
              match is_id_sface s with
              | None -> `Implicit
              | Some _ -> lam_implicit in
            (NFamOf (), Snoc (acc, (x, implicit))) in
          unparse_lam cube vars
            (snd (Fold.fold_map_left { foldmap = (fun s acc x -> folder s acc x) } xs x))
            inner li ri
      | _ -> unparse_lam_done cube vars xs body li ri)
  | _ -> unparse_lam_done cube vars xs body li ri

(* Once we hit either a non-abstraction or a different kind of abstraction, we pick the appropriate notation to use for the abstraction, depending on the kind of variables.  Note that both are (un)parsed as binary operators whose left-hand argument is an "application spine" of variables, produced here by unparse_abs. *)
and unparse_lam_done : type mode n lt ls rt rs s.
    [ `Cube | `Normal ] ->
    n Names.t ->
    (string * [ `Explicit | `Implicit ]) Bwd.t ->
    (mode, n, s) term ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun cube vars xs body li ri ->
  let notn, mapsto =
    match cube with
    | `Cube -> (cubeabs, Token.DblMapsto)
    | `Normal -> (abs, Mapsto) in
  (* Of course, if we don't fit in the tightness interval, we have to parenthesize. *)
  match
    ( No.Interval.contains li No.minus_omega_plus_one,
      No.Interval.contains ri No.minus_omega_plus_one )
  with
  | Some left_ok, Some right_ok ->
      let li_ok = No.lt_trans Any_strict left_ok No.minusomegaplusone_lt_plusomega in
      let first = unparse_abs xs li li_ok No.minusomegaplusone_lt_plusomega in
      let last = unparse vars body (interval_right notn) ri in
      unlocated (infix ~notn ~first ~inner:(Single (wstok mapsto)) ~last ~left_ok ~right_ok)
  | _ ->
      let first =
        unparse_abs xs No.Interval.entire (No.le_plusomega No.minus_omega)
          No.minusomegaplusone_lt_plusomega in
      let last = unparse vars body (interval_right notn) No.Interval.entire in
      let left_ok = No.minusomega_lt_minusomegaplusone in
      let right_ok = No.minusomega_lt_minusomegaplusone in
      parenthesize
        (unlocated (infix ~notn ~first ~inner:(Single (wstok mapsto)) ~last ~left_ok ~right_ok))

(* If a term is a natural number numeral (a chain of 'suc' constructors applied to a 'zero' or a 'one' constructor), unparse it as that numeral.  If it is a "generalized numeral" (a chain of 'suc' constructors applied to something else), look for a notation registered to write iterated successors with (see Scope.Situation.set_successor), and unparse it using this notation applied to the term the chain ends in and the count of successors, for instance 'x+2' for 'suc. (suc. x)'.  If it is none of these, return None. *)
and unparse_numeral : type mode n lt ls rt rs.
    n Names.t ->
    (mode, n, kinetic) term ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located option =
 fun vars tm li ri ->
  (* As in parsing, it would be better not to hardcode these constructor names. *)
  let zero = Constr.intern "zero" in
  let one = Constr.intern "one" in
  let suc = Constr.intern "suc" in
  let make_numeral dim k =
    let tm = unparser_of_fn { unparse = (fun _ _ -> unlocated (Ident ([ string_of_int k ], []))) } in
    Some (unparse_act ~sort:(`Other, `Other) Names.empty_unknown tm (deg_zero dim) li ri) in
  let rec getsucs : type c.
      c Names.t -> (mode, c, kinetic) term -> int -> (lt, ls, rt, rs) parse located option =
   fun vars tm k ->
    match tm with
    | Term.Constr (c, dim, []) when c = zero -> make_numeral dim k
    | Term.Constr (c, dim, []) when c = one -> make_numeral dim (k + 1)
    | Term.Constr (c, _, [ (Modal (filter, plus, arg), `Explicit) ]) when c = suc -> (
        (* Currently, only "suc" constructors with non-modal argument can be displayed as (generalized) numerals. *)
        match Modality.compare_id (Modality.filter_modality filter) with
        | Eq -> getsucs (Names.add_lock vars plus) (CubeOf.find_top arg) (k + 1)
        | Neq -> None)
    | _ -> (
        match Scope.Situation.successor () with
        | Some { notn = Wrap notn; pat_slots; val_args = _; inner_symbols; keys = _ }
          when k > 0 && List.length pat_slots = 2 ->
            let base = unparser_of_term vars tm in
            let count =
              unparser_of_fn { unparse = (fun _ _ -> unlocated (Ident ([ string_of_int k ], []))) }
            in
            Some (unparse_notation notn [ base; count ] inner_symbols li ri)
        | _ -> None) in
  getsucs vars tm 0

and unparse_act : type n lt ls rt rs a b.
    sort:[ `Type | `Function | `Other ] * [ `Canonical | `Other ] ->
    n Names.t ->
    unparser ->
    (a, b) deg ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun ~sort vars tm s li ri ->
  match is_id_deg s with
  | Some _ -> tm.unparse li ri
  | None -> (
      let max = Display.degeneracy_names () in
      match name_of_deg ~sort ~max s with
      | Some (str, k) ->
          (* An iterated reflexivity is displayed as iterated applications of its name, like "refl (refl x)"; each application becomes the argument of the next one, so that the inner ones get parenthesized. *)
          let rec iterate : int -> unparser -> unparser =
           fun k tm ->
            if k <= 0 then tm
            else
              iterate (k - 1)
                (unparser_of_fn
                   {
                     unparse = (fun li ri -> unparse_spine vars (`Degen str) (Snoc (Emp, tm)) li ri);
                   }) in
          (iterate k tm).unparse li ri
      | None ->
          unlocated
            (Superscript (Some (tm.unparse li No.Interval.empty), unlocated (string_of_deg s), [])))

(* We unparse instantiations like application spines, since that is how they are represented in user syntax, unless they are instantiations of a degenerated type with a notation, like x=y for Id A x y. *)
and unparse_inst : type mode n n' lt ls rt rs m k mk s.
    (* We allow the type and its instantiation arguments to be in different contexts, for use in unparse_higher_pi. *)
    n Names.t ->
    (mode, n, s) term ->
    n' Names.t ->
    (m, k, mk, (mode, n', kinetic) term) TubeOf.t ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars ty argvars tyargs li ri ->
  match (D.compare_zero (TubeOf.uninst tyargs), D.compare_zero (TubeOf.inst tyargs), ty) with
  (* A fully instantiated higher pi-type we can unparse prettily.  The instantiation is at the outer (unfiltered) dimension, that of the codomains. *)
  | Zero, Pos _, Pi { x; filter; implicit; doms = Modal (_, plus, doms); cods } -> (
      match D.compare (TubeOf.inst tyargs) (CodCube.dim cods) with
      | Eq ->
          let Eq = D.plus_uniq (TubeOf.plus tyargs) (D.zero_plus (TubeOf.inst tyargs)) in
          let tyargs = TubeOf.mmap { map = (fun _ [ x ] -> Names.Named (argvars, x)) } [ tyargs ] in
          unparse_higher_pi vars Emp x filter implicit plus doms cods tyargs li ri
      | Neq ->
          fatal (Dimension_mismatch ("unparsing higher pi", TubeOf.inst tyargs, CodCube.dim cods)))
  | _ ->
      let tyargs = TubeOf.mmap { map = (fun _ [ x ] -> Names.Named (argvars, x)) } [ tyargs ] in
      unparse_named_inst vars ty tyargs li ri

(* A notation for a degeneracy of a type, such as "x = y ≔ Id (_ : Type) x y", is displayed for exactly the instantiations that it elaborates to: a full instantiation of that degeneracy of a 0-dimensional type in the universe of the mode named in its definition.  Since the only degeneracy that can act on a 0-dimensional type and be fully instantiated is a reflexivity, we include the higher-dimensional universe of that dimension, which is that reflexivity of the 0-dimensional universe.  The mode of the degenerated type is that of the name-context, if known, or that of the universe. *)
and unparse_deg_inst : type mode n m k mk s.
    n Names.t ->
    (mode, n, s) term ->
    (m, k, mk, mode Names.named_term) TubeOf.t ->
    (Notation.t
    * unparser list
    * [ `Single of Token.t | `Multiple of Token.t * Token.t option list * Token.t ])
    option =
 fun vars ty tyargs ->
  let open Monad.Ops (Monad.Maybe) in
  let is_refl : type a b. a D.t -> b D.t -> bool =
   fun dom cod ->
    D.length dom = 1
    &&
    match D.compare_zero cod with
    | Zero -> true
    | Pos _ -> false in
  (* The degenerated type may be behind keys, as it is when it is a variable behind a lock.  If those keys are omitted from the display, as unparse_key would decide, so is our notation's operand, and we display it in the context of their body. *)
  let rec deg_operand : type a s.
      a Names.t -> (mode, a, s) term -> [ `Print | `Omit ] option -> (string * unparser) option =
   fun vars ty decided ->
    match ty with
    | Act (_, tm, s, _) when is_refl (dom_deg s) (cod_deg s) ->
        return (string_of_deg s, unparser_of_term vars tm)
    | Key { tm; cell; plus_tgt = Plus_with_locks (comp, _); plus_src } ->
        let decided =
          match decided with
          | Some decided -> decided
          | None -> decide_keys cell tm in
        if Modalcell.is_id cell || decided = `Omit then
          deg_operand (Names.add_lock (Names.split vars comp) plus_src) tm (Some decided)
        else None
    | _ -> None in
  let* deg, mode, operand =
    match ty with
    | UU (mode, n) when is_refl n D.zero ->
        return
          ( string_of_dim n,
            Modal.Mode.name mode,
            unparser_of_fn
              { unparse = (fun li ri -> unparse_universe vars mode D.zero !universes li ri) } )
    | _ ->
        let* deg, operand = deg_operand vars ty None in
        let* (Wrap mode) = Names.mode vars in
        return (deg, Modal.Mode.name mode, operand) in
  let* () =
    match D.compare_zero (TubeOf.uninst tyargs) with
    | Zero -> return ()
    | Pos _ -> None in
  let* { notn; pat_slots; val_args; inner_symbols; keys = _ } =
    Scope.Situation.unparse (`Deg (deg, `Type mode)) in
  let args = ref Bwd.Emp in
  TubeOf.miter { it = (fun _ [ x ] -> args := Snoc (!args, x)) } [ tyargs ];
  let args = Bwd.to_list !args in
  let* k, val_args =
    match val_args with
    | Arg (k, _) :: val_args when List.length val_args = List.length args -> return (k, val_args)
    | _ -> None in
  (* If the operand is omitted, re-elaborating the notation has to solve for it, which it can do if one of the arguments synthesizes. *)
  let* () =
    if Option.is_some k || List.exists (fun (Names.Named (_, x)) -> synths x) args then return ()
    else None in
  let map =
    List.fold_left2
      (fun map a (Names.Named (xvars, x)) ->
        match a with
        | User.Arg (Some k, _) -> map |> StringMap.add k (unparser_of_term xvars x)
        | Arg (None, _) | Abs _ -> map)
      (match k with
      | Some k -> StringMap.singleton k operand
      | None -> StringMap.empty)
      val_args args in
  (* The arguments of a degeneracy notation are explicit, so it binds no variables. *)
  let args =
    List.map
      (function
        | User.Pattern.Plain (k, _) ->
            StringMap.find_opt k map <|> Anomaly "not found in unparse_deg_inst"
        | Typed _ -> fatal (Anomaly "typed binder in degeneracy notation"))
      pat_slots in
  return (notn, args, inner_symbols)

and unparse_named_inst : type mode n lt ls rt rs m k mk s.
    n Names.t ->
    (mode, n, s) term ->
    (m, k, mk, mode Names.named_term) TubeOf.t ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars ty tyargs li ri ->
  match unparse_deg_inst vars ty tyargs with
  | Some (Wrap notn, args, inner_symbols) -> unparse_notation notn args inner_symbols li ri
  | None -> unparse_inst_spine vars ty tyargs li ri

and unparse_inst_spine : type mode n lt ls rt rs m k mk s.
    n Names.t ->
    (mode, n, s) term ->
    (m, k, mk, mode Names.named_term) TubeOf.t ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars ty tyargs li ri ->
  (* To append the entries in a tube to a Bwd, we iterate through it with a Bwd reference. *)
  let s : unparser Bwd.t ref = ref Bwd.Emp in
  TubeOf.miter
    {
      it =
        (fun fa [ Names.Named (xvars, x) ] ->
          (* We include the argument explicitly if it is codimension-1. *)
          match is_codim1 fa with
          | Some () ->
              s := Snoc (!s, unparser_of_spine_arg xvars (Spine_arg (Right Eq, x, `Explicit)))
          | None -> (
              (* We include it implicitly if display of implicits is on. *)
              match Display.implicits () with
              | `Show ->
                  s := Snoc (!s, unparser_of_spine_arg xvars (Spine_arg (Right Eq, x, `Implicit)))
              | `Hide ->
                  (* We also include it implicitly if its codimension-1 envelope is non-synthesizing *)
                  let (Tface_of fa1) = codim1_envelope fa in
                  let (Named (_, x1)) = TubeOf.find tyargs fa1 in
                  if synths x1 then ()
                  else
                    s := Snoc (!s, unparser_of_spine_arg xvars (Spine_arg (Right Eq, x, `Implicit)))
              ));
    }
    ~ifzero:(fun () ->
      s :=
        Snoc
          ( !s,
            unparser_of_fn
              { unparse = (fun li ri -> unparse_notation Postprocess.dot [] (`Single Dot) li ri) }
          ))
    [ tyargs ];
  let args = !s in
  unparse_spine vars (`Term ty) args li ri

(* We group together all the 0-dimensional or non-instantiated higher dependent pi-types in a notation, so we recursively descend through the term picking those up until we find a non-pi-type, a higher-dimensional pi-type, or a non-dependent pi-type, in which case we pass it off to unparse_pis_final. *)
and unparse_pis : type mode a lt ls rt rs.
    [ `Arrow | `DblArrow ] ->
    (No.strict opn, No.zero, No.nonstrict opn) notation ->
    a Names.t ->
    unparser Bwd.t ->
    (mode, a, kinetic) term ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun dim notn vars accum tm li ri ->
  match tm with
  | Pi { x; filter; implicit; doms = Modal (modality, plus, doms); cods } -> (
      match (D.compare_zero (CodCube.dim cods), dim) with
      | Zero, `Arrow | Pos _, `DblArrow -> (
          (* Nontrivially modal pi-types are always printed dependently, and so are implicit ones, since there is no non-dependent implicit arrow. *)
          match (top_variable x, Modality.compare_id modality, implicit) with
          | (`Anon _ as anon), Eq, `Explicit ->
              (* non-dependent pi-type *)
              let _, newvars = Names.add vars (singleton_variables (CubeOf.dim doms) anon) in
              let dim =
                match dim with
                | `Arrow -> `Arrow None
                | `DblArrow -> `DblArrow in
              unparse_pis_final dim notn vars accum
                (unparser_of_fn
                   {
                     unparse =
                       (fun li ri ->
                         unparse_arrow dim notn
                           (unparser_of_term (Names.add_lock vars plus) (CubeOf.find_top doms))
                           (unparser_of_term newvars (cod_top filter cods))
                           li ri);
                   })
                li ri
          | x, _, _ ->
              (* dependent pi-type *)
              let Variables (_, _, x), newvars =
                Names.add vars (singleton_variables (CubeOf.dim doms) x) in
              unparse_pis dim notn newvars
                (Snoc
                   ( accum,
                     unparser_of_fn
                       {
                         unparse =
                           (fun _ _ ->
                             unparse_pi_dom ~implicit:(implicit = `Implicit) (NICubeOf.find_top x)
                               (Modality.name modality)
                               (unparse (Names.add_lock vars plus) (CubeOf.find_top doms)
                                  No.Interval.entire No.Interval.entire));
                       } ))
                (cod_top filter cods) li ri)
      | _ ->
          let dim =
            match dim with
            | `Arrow -> `Arrow None
            | `DblArrow -> `DblArrow in
          unparse_pis_final dim notn vars accum (unparser_of_term vars tm) li ri)
  | _ ->
      let dim =
        match dim with
        | `Arrow -> `Arrow None
        | `DblArrow -> `DblArrow in
      unparse_pis_final dim notn vars accum (unparser_of_term vars tm) li ri

(* The arrow in both dependent and non-dependent pi-types is (un)parsed as a binary operator.  In the dependent case, its left-hand argument looks like an "application spine" of ascribed variables.  Of course, it may have to be parenthesized. *)
and unparse_arrow : type lt ls rt rs m.
    [ `Arrow of m D.t option | `DblArrow ] ->
    (No.strict opn, No.zero, No.nonstrict opn) notation ->
    unparser ->
    unparser ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun dim notn dom cod li ri ->
  let tok =
    match dim with
    | `Arrow None -> sstok Arrow ""
    | `Arrow (Some dim) -> sstok Arrow (string_of_dim dim)
    | `DblArrow -> wstok DblArrow in
  match (No.Interval.contains li No.zero, No.Interval.contains ri No.zero) with
  | Some left_ok, Some right_ok ->
      let first = dom.unparse li (interval_left notn) in
      let last = cod.unparse (interval_right notn) ri in
      unlocated (infix ~notn ~first ~inner:(Single tok) ~last ~left_ok ~right_ok)
  | _ ->
      let first = dom.unparse No.Interval.entire (interval_left notn) in
      let last = cod.unparse (interval_right notn) No.Interval.entire in
      let left_ok = No.minusomega_lt_zero in
      let right_ok = No.minusomega_lt_zero in
      parenthesize (unlocated (infix ~notn ~first ~inner:(Single tok) ~last ~left_ok ~right_ok))

and unparse_pis_final : type n lt ls rt rs m.
    [ `Arrow of m D.t option | `DblArrow ] ->
    (No.strict opn, No.zero, No.nonstrict opn) notation ->
    n Names.t ->
    unparser Bwd.t ->
    unparser ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun dim notn vars accum tm li ri ->
  match split_first accum with
  | None -> tm.unparse li ri
  | Some (dom0, accum) ->
      unparse_arrow dim notn
        (unparser_of_fn
           { unparse = (fun li ri -> unparse_spine vars (`Unparser dom0) accum li ri) })
        tm li ri

(* Unparse a single domain of a dependent pi-type. *)
and unparse_pi_dom : type lt ls rt rs.
    ?implicit:bool ->
    string ->
    string list ->
    (No.minus_omega, No.nonstrict, No.minus_omega, No.nonstrict) parse located ->
    (lt, ls, rt, rs) parse located =
 fun ?(implicit = false) x modality dom ->
  let ldelim, rdelim = if implicit then (Token.LBrace, Token.RBrace) else (LParen, RParen) in
  let obs = Emp <: Term (unlocated (Ident ([ x ], []))) <: mktok Colon in
  let obs =
    match modality with
    | [] -> obs
    | m :: ms ->
        let fn = unlocated (Ident ([ m ], [])) in
        let left_ok, right_ok = (No.le_refl No.plus_omega, No.le_refl No.plus_omega) in
        let modalities =
          List.fold_left
            (fun fn m ->
              unlocated (App { fn; arg = unlocated (Ident ([ m ], [])); left_ok; right_ok }))
            fn ms in
        obs <: Term modalities <: mktok (Op "|") in
  unlocated
    (outfix ~notn:Postprocess.ascvar
       ~inner:(Multiple (wstok ldelim, obs <: Term dom, wstok rdelim)))

and unparse_higher_pi : type dom modality mode a am lt ls rt rs k n.
    a Names.t ->
    unparser Bwd.t ->
    k variables ->
    (dom, modality, mode, k, n) Modality.filter_dim ->
    implicitness ->
    (a, mode, modality, dom, am) plus_lock ->
    (k, (dom, am, kinetic) term) CubeOf.t ->
    (n, dom * modality * mode * a) CodCube.t ->
    (D.zero, n, n, mode Names.named_term) TubeOf.t ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars accum xs filter pi_implicit plus doms cods tyargs li ri ->
  let modality = Modality.filter_modality filter in
  let n = CodCube.dim cods in
  let kfilter = Modality.filter_idempotent filter in
  (* Make all the variables ordinary ones by suffixing them with face names *without* a separating ".", and making sure that they all have some name. *)
  let xs, newvars = Names.add_full vars xs in
  let (Has_plus_lock xsplus) = plus_lock modality in
  let lockedvars = Names.add_lock newvars xsplus in
  (* Unparse each domain, instantiate it at the appropriate variables corresponding to its faces, and parenthesize or brace it to become a pi-type domain, adding them all to the accumulated list of domains. *)
  let accum = ref accum in
  CubeOf.miter
    {
      it =
        (fun s [ (dom : (dom, am, kinetic) term) ] ->
          let k = dom_sface s in
          let x = find_variable s xs in
          let xargs =
            TubeOf.build D.zero (D.zero_plus k)
              {
                build =
                  (fun fa ->
                    Var
                      (Index
                         ( Now,
                           comp_sface s (sface_of_tface fa),
                           kfilter,
                           plus_with_locks_of_plus_lock xsplus )));
              } in
          (* The boundary domains are always in braces, and so is the top one if the pi-type is implicit. *)
          let implicit = Option.is_none (is_id_sface s) || pi_implicit = `Implicit in
          (* Here we use the flexibility allowed by unparse_inst to have the type and the instantiation arguments in different contexts, since the type is not in the context extended by the new variables.  However, it's important that we get the context for the type by *removing* those new variables from newvars, rather than using the original vars, since that retains the extra information stored in a Names.t about how many copies of a variable there have been, for future renaming use.  *)
          let dom =
            unparse_inst
              (Names.add_lock (Names.remove newvars Now) plus)
              dom lockedvars xargs No.Interval.entire No.Interval.entire in
          let m = Modality.name modality in
          accum :=
            Snoc (!accum, unparser_of_fn { unparse = (fun _ _ -> unparse_pi_dom ~implicit x m dom) }));
    }
    [ doms ];
  let accum = !accum in
  (* The instantiation arguments 'tyargs' should already all be eta-expanded, since readback eta-expands the instantiation arguments of higher pi-types.  So we can descend into those abstractions and add the appropriate variables on which they depend to their unparsing contexts. *)
  let tyargs =
    let map : type kk. (kk, D.zero, n, n) tface -> mode Names.named_term -> mode Names.named_term =
     fun s (Names.Named (type b) ((lamvars, lam) : b Names.t * (mode, b, kinetic) term)) ->
      (* The variables bound by the eta-expanded lambda at a face of n form the cube of the corresponding *filtered* face. *)
      match Modality.filter_sface filter (sface_of_tface s) with
      | Filter_sface
          (type ks)
          ((fb, sfilter) : (ks, k) sface * (dom, modality, mode, ks, kk) Modality.filter_dim) -> (
          let lam_xs = sub_variables fb xs in
          let _, (lamvars : (b, (modality, ks) dim_entry) snoc Names.t) =
            Names.add_strings lamvars lam_xs in
          match lam with
          | Lam (ys, nd, lfilter, _, body) -> (
              let _ = ys in
              match
                ( D.compare nd (dom_tface s),
                  Modality.compare (Modality.filter_modality lfilter) modality )
              with
              | Eq, Eq ->
                  let Eq = Modality.filter_uniq lfilter sfilter in
                  Named (lamvars, body)
              | Neq, _ -> fatal (Dimension_mismatch ("unparse_higher_pi lam", nd, dom_tface s))
              | _, Neq ->
                  fatal
                    (Modality_mismatch
                       ( `Internal,
                         "unparse_higher_pi lam",
                         Modality.filter_modality lfilter,
                         modality )))
          | nonlam ->
              (* This case happens when we are recursively working with the domains of another higher pi-type. *)
              let (Has_plus_lock plusm) = plus_lock modality in
              let sfilter' = Modality.filter_idempotent sfilter in
              let iplusm = plus_with_locks_of_plus_lock plusm in
              let lamargs =
                CubeOf.build (dom_sface fb)
                  { build = (fun fa -> Var (Index (Now, fa, sfilter', iplusm))) } in
              Named
                ( lamvars,
                  App
                    ( Kinetic,
                      weaken_dim (dom_sface fb) sfilter' nonlam,
                      dom_tface s,
                      sfilter,
                      (* The instantiation arguments of an implicit higher function-type are implicit functions. *)
                      pi_implicit,
                      Modal (modality, plusm, lamargs) ) )) in
    TubeOf.mmap { map = (fun s [ lam ] -> map s lam) } [ tyargs ] in
  (* We only need the top codomain. *)
  match cod_top filter cods with
  | Pi
      {
        x = newxs;
        filter = newfilter;
        implicit = newimplicit;
        doms = Modal (_, newplus, newdoms);
        cods = newcods;
      } -> (
      (* If it's another pi-type, it must be of the same outer dimension since it is an (uninstantiated!) n-dimensional type, and we continue recursively. *)
      match D.compare (CodCube.dim newcods) n with
      | Eq ->
          unparse_higher_pi newvars accum newxs newfilter newimplicit newplus newdoms newcods tyargs
            li ri
      | Neq -> fatal (Dimension_mismatch ("unparse_higher_pi recursion", CodCube.dim newcods, n)))
  (* It might also be a *partially* instantiated *higher* dimensional pi-type, in which case we combine the instantiation arguments to make it fully instantiated.  We don't continue accumulating domains as in the previous case, though, because in this case the codomain has different dimension, and hence needs its own arrow. *)
  | Inst
      ( _,
        Pi
          {
            x = newxs;
            filter = newfilter;
            implicit = newimplicit;
            doms = Modal (_, newplus, newdoms);
            cods = newcods;
          },
        newtyargs ) -> (
      match
        ( D.compare (TubeOf.out newtyargs) (CodCube.dim newcods),
          D.compare (TubeOf.uninst newtyargs) (TubeOf.inst tyargs) )
      with
      | Eq, Eq ->
          let newtyargs =
            TubeOf.mmap { map = (fun _ [ x ] -> Names.Named (newvars, x)) } [ newtyargs ] in
          let plustyargs = TubeOf.plus_tube (TubeOf.plus newtyargs) newtyargs tyargs in
          let tm =
            unparser_of_fn
              {
                unparse =
                  (fun li ri ->
                    unparse_higher_pi newvars Emp newxs newfilter newimplicit newplus newdoms
                      newcods plustyargs li ri);
              } in
          unparse_pis_final (`Arrow (Some (CodCube.dim cods))) arrow vars accum tm li ri
      | Neq, _ ->
          fatal
            (Dimension_mismatch
               ("nested unparse higher pi", TubeOf.out newtyargs, CodCube.dim newcods))
      | _, Neq ->
          fatal
            (Dimension_mismatch
               ("nested unparse higher pi", TubeOf.uninst newtyargs, TubeOf.inst tyargs)))
  | cod ->
      (* When it's time to finish, we unparse the eventual codomain and instantiate it at the unparsed bodies of all the lambda tyargs. *)
      let tm =
        unparser_of_fn { unparse = (fun li ri -> unparse_named_inst newvars cod tyargs li ri) }
      in
      unparse_pis_final (`Arrow (Some (CodCube.dim cods))) arrow vars accum tm li ri

(* The exported unparsing function, which displays a term again with some names reserved if any of its bound variables would capture a constant (see Captures above). *)
let unparse : type mode n lt ls rt rs s.
    n Names.t ->
    (mode, n, s) term ->
    (lt, ls) No.iinterval ->
    (rt, rs) No.iinterval ->
    (lt, ls, rt, rs) parse located =
 fun vars tm li ri ->
  let context = Names.is_used vars in
  let rec go vars =
    let captures = { Captures.context; captured = [] } in
    let result = Captures.R.run ~env:captures @@ fun () -> unparse vars tm li ri in
    match captures.captured with
    | [] -> result
    | captured -> go (Names.reserve captured vars) in
  go vars

(* Unparse a term context, given a vector of variable names obtained by pre-uniquifying a variable list, and a list of names for the empty context that nevertheless remembers the variables in that vector, as produced by Names.uniquify_vars.  Yields not only the list of unparsed terms/types, but a corresponding list of names that can be used to unparse further objects in that context. *)
let rec unparse_ctx : type dom modality mode a b.
    Names.uniquified_vars ->
    (dom, modality, mode) Modality.t ->
    (string * [ `Original | `Renamed ], a) Bwv.t ->
    (mode, a, b) ordered_termctx ->
    b Names.t * Print.printed_entry Bwd.t =
 fun names lock vars ctx ->
  let module S = struct
    type t = Print.printed_entry Bwd.t
  end in
  match ctx with
  | Emp mode -> (Names.of_uniquified_vars ~mode names, Emp)
  | Lock (ctx, newlock) ->
      let (Comp ll) = Modality.comp lock in
      let names, out = unparse_ctx names (Modality.comp_out (Modality.of_gen newlock) ll) vars ctx in
      (Names.add_lock names (plus_lock_suc (plus_no_lock (Modality.Gen.tgt newlock)) newlock), out)
  | Weaken (ctx, _) ->
      (* A weakening entry is a variable hidden by a lock or key: it is still in textual scope, so that its name shadows a constant or an earlier variable, but it can't be used and its type isn't available.  So we display it with a placeholder type and a marker. *)
      let (Snoc (vars, (x, orig))) = vars in
      let names, result = unparse_ctx names lock vars ctx in
      let renamed =
        match orig with
        | `Renamed -> true
        | `Original -> false in
      ( names,
        Snoc
          ( result,
            {
              var = x;
              modality = [];
              renamed;
              hidden = true;
              lock = [];
              tm = None;
              ty = Wrap (unlocated (Placeholder []));
            } ) )
  | Ext
      (type edom emod a' x b' bm n)
      ((ctx, { plus_lock; bindings; filter = _; vis; vars = evars }, af) :
        (mode, a', b') ordered_termctx
        * (edom, emod, mode, x, n, b', b, bm) Term.entry
        * (a', x, a) N.plus) -> (
      let vars, xs = Bwv.unappend af vars in
      let names, result = unparse_ctx names lock vars ctx in
      match (evars, vis) with
      (* An invisible alias has neither raw nor checked variables, so there is nothing to display or name. *)
      | Alias, Invis _ -> (names, result)
      | Vars, Invis { hints = _; name = Some x } ->
          (* An invisible entry with a name is bound by a match pattern that omits an implicit argument of a constructor.  The user can't refer to it, but other entries can mention it, so we display it, marked as not in scope. *)
          let Variables (_, _, xs), names =
            Names.add names
              (singleton_variables (CubeOf.dim bindings) (binder_name_of_option (Some x))) in
          let x = NICubeOf.find_top xs in
          let modality = Modality.name (plus_lock_modality plus_lock) in
          let xnames = Names.add_lock names plus_lock in
          let lock = Modality.name lock in
          let result = ref result in
          CubeOf.miter
            {
              it =
                (fun fa [ (b : (edom, bm) binding) ] ->
                  let ty = Wrap (unparse xnames b.ty No.Interval.entire No.Interval.entire) in
                  let tm =
                    Option.map
                      (fun t -> Wrap (unparse xnames t No.Interval.entire No.Interval.entire))
                      b.tm in
                  (* It is a single cube variable, so its faces are named with suffixes, unless it is zero-dimensional. *)
                  let var =
                    match D.compare_zero (CubeOf.dim bindings) with
                    | Zero -> x
                    | Pos _ -> x ^ "." ^ string_of_sface fa in
                  result :=
                    Snoc (!result, { var; modality; renamed = true; hidden = false; lock; tm; ty }));
            }
            [ bindings ];
          (names, !result)
      | Vars, Invis { hints; name = None } ->
          (* An invisible entry takes no raw variable, so it is not anything the user wrote but an internal device: the self-variable of a datatype's constructors, or a variable of one of the scratch contexts that readback, evaluation of a term context, and bind_some build.  So we display nothing for it.  But it must still take its place in the name context, since the variable indices of everything after it count it, and if a displayed term ever did mention such a variable, that is where its name would come from.  As elsewhere, we treat it as consisting of all nameless variables, using any display hints recorded from their types at readback time. *)
          let _, names = Names.add names (singleton_variables (CubeOf.dim bindings) (`Anon hints)) in
          (names, result)
      | _, Vis { dim; plusdim; names = cube; hasfields; fields; fplus } ->
          let modality = Modality.name (plus_lock_modality plus_lock) in
          (* First we split off the field variables, if any. *)
          let xs, fs = Bwv.unappend fplus xs in
          (* Now we assemble the variable names we got from the uniquified variable list into a cube, iterating backwards so that the indices match those of the Bwv.  We ignore the variable names given in the context, but we use their cube to ensure statically that we got the right number of uniquified names.  *)
          let module T = struct
            type 'n t = (string * [ `Original | `Renamed ], 'n) Bwv.t
          end in
          let module Fold = NICubeOf.Traverse (T) in
          let do_var : type left m n.
              (m, n) sface ->
              (left, m, binder_name) NFamOf.t ->
              left N.suc T.t ->
              left T.t * (left, m, string * [ `Original | `Renamed ]) NFamOf.t =
           fun _ (NFamOf _) (Snoc (xs, x)) -> (xs, NFamOf x) in
          let _, vardata = Fold.fold_map_right { foldmap = do_var } cube xs in
          (* Then we project out the variable names alone.  TODO: Can we do this as part of the same iteration?  It would require a two-output version of the traversal.  *)
          let projector : type left m n.
              (m, n) sface ->
              (left, m, string * [ `Original | `Renamed ]) NFamOf.t ->
              (left, m, string) NFamOf.t =
           fun _ (NFamOf (x, _)) -> NFamOf x in
          let xs = NICubeOf.map { map = projector } vardata in
          (* With the variables projected out, we add them to the Names.t, if they are a cube of variables.  We use Names.unsafe_add because at this point the variables have already been uniquified by Names.uniquify_vars.  An alias doesn't extend the checked context, so it adds nothing to the list of cubes of names, but we display its values like those of let-bound variables. *)
          let fnames =
            Bwv.mmap (fun [ (x, _); (f, _, _) ] -> (Field.to_string f, x)) [ fs; fields ] in
          let (names : b Names.t) =
            match evars with
            | Vars -> Names.unsafe_add names (Variables (dim, plusdim, xs)) (Bwv.to_bwd fnames)
            | Alias -> names in
          let xnames = Names.add_lock names plus_lock in
          let lock = Modality.name lock in
          (* Then we iterate forwards through the bindings, unparsing them with these names and adding them to the result. *)
          let do_binding fab (b : (edom, bm) binding) (res : S.t) : unit * S.t =
            match (hasfields, is_id_sface fab) with
            | Has_fields, Some _ -> ((), res)
            | _ ->
                let ty = Wrap (unparse xnames b.ty No.Interval.entire No.Interval.entire) in
                let tm =
                  Option.map
                    (fun t -> Wrap (unparse xnames t No.Interval.entire No.Interval.entire))
                    b.tm in
                let (SFace_of_plus (_, fa, fb)) = sface_of_plus plusdim fab in
                let fastr = "." ^ string_of_sface fa in
                let add_fa =
                  match D.compare (cod_sface fa) D.zero with
                  | Eq -> fun y -> y
                  | Neq -> fun y -> y ^ fastr in
                let x, orig = NICubeOf.find vardata fb in
                let x = add_fa x in
                let renamed =
                  match orig with
                  | `Renamed -> true
                  | `Original -> false in
                let res = Snoc (res, { var = x; modality; renamed; hidden = false; lock; tm; ty }) in
                ((), res) in
          let result = ref result in
          CubeOf.miter
            { it = (fun fab [ b ] -> result := snd (do_binding fab b !result)) }
            [ bindings ];
          (* Finally, we iterate forwards through the fields as well, unparsing their types and adding them to the result also. *)
          Bwv.miter
            (fun [ (x, orig); (_, _, ty) ] ->
              let ty = Wrap (unparse xnames ty No.Interval.entire No.Interval.entire) in
              let renamed =
                match orig with
                | `Renamed -> true
                | `Original -> false in
              result :=
                Snoc (!result, { var = x; modality; renamed; hidden = false; lock; tm = None; ty }))
            [ fs; fields ];
          (* If an alias is zero-dimensional and its value is a metavariable, we record its name for that metavariable (see Names.add_alias). *)
          let names =
            match (evars, D.compare_zero (CubeOf.dim bindings), (CubeOf.find_top bindings).tm) with
            | Alias, Zero, Some tm -> Names.add_alias names (fst (NICubeOf.find_top vardata)) tm
            | _ -> names in
          (names, !result))

(* See the explanation of this function in Core.Reporter. *)
let () =
  let open PPrint in
  let open Print in
  Reporter.printer :=
    fun pr ->
      Reporter.try_with ~fatal:(fun d ->
          match d.message with
          (* A dependent error means the term depends on a part that already failed, such as a failed match branch.  Then the message we are printing is just a consequence of that failure, so we let the dependent error replace it. *)
          | Dependent _ -> fatal_diagnostic d
          | _ ->
              Reporter.Code.PrintingError.read () d.message;
              string "_UNPRINTABLE")
      @@ fun () ->
      Readback.Displaying.run ~env:true @@ fun () ->
      Readback.Unifying.run ~env:None @@ fun () ->
      match pr with
      | PUnit -> empty
      | PAnd (x, y) -> print x ^^ utf8string " and " ^^ print y
      | PInt i -> string (string_of_int i)
      | PString str -> utf8string str
      | PField f -> utf8string (Field.to_string f)
      | PConstr c -> utf8string (Constr.to_string c)
      | PLevel i -> string (Printf.sprintf "(%d,%d)" (fst i) (snd i))
      | PTerm (ctx, tm) ->
          pp_complete_term
            (Wrap (unparse (Names.of_ctx ctx) tm No.Interval.entire No.Interval.entire))
            `None
      (* A displayed value or head is limited to the display size. *)
      | PHead (ctx, h, apps) ->
          let rtm, truncated =
            budgeted (Display.size ()) (fun () -> readback_unequal_head ctx h apps) in
          pp_complete_term
            (Wrap (unparse (Names.of_ctx ctx) rtm No.Interval.entire No.Interval.entire))
            `None
          ^^ pp_truncated truncated
      | PVal (ctx, tm) ->
          let rtm, truncated = budgeted (Display.size ()) (fun () -> readback_val ctx tm) in
          pp_complete_term
            (Wrap (unparse (Names.of_ctx ctx) rtm No.Interval.entire No.Interval.entire))
            `None
          ^^ pp_truncated truncated
      | PNormal (ctx, tm) ->
          let rtm, truncated = budgeted (Display.size ()) (fun () -> readback_nf ctx tm) in
          pp_complete_term
            (Wrap (unparse (Names.of_ctx ctx) rtm No.Interval.entire No.Interval.entire))
            `None
          ^^ pp_truncated truncated
      | PConstant name -> utf8string (String.concat "." (Scope.name_of name))
      | PMeta v -> utf8string (meta_name v)
      | PHole (origin, vars, termctx, ty) ->
          (* The context and type of a hole are stored as terms, read back (not for display) at the moment the hole was created.  Since then, other holes appearing in them may have been solved, and constants that were being defined may have acquired definitions.  Thus, before displaying a hole we re-evaluate its context and type in the current global state and read them back again for display, so that the user sees an up-to-date goal.  (This is also what happens when the hole is actually solved: "solve" evaluates the stored context and type in the current state, so the type displayed here is the one that a solution will be checked against.)  This must happen before we rewind to the hole's origin below, since that would undo later solutions and definitions.  If anything goes wrong with the re-evaluation, we fall back on displaying the stored context and type (except that internal errors are still reported). *)
          let (Permute (p, ctx) as termctx), ty =
            Reporter.discard_errors ~fallback:(fun () -> (termctx, ty)) @@ fun () ->
            let ctx = Norm.eval_ctx termctx in
            let ety = Norm.eval_term (Ctx.env ctx) ty in
            (* They are displayed, so they are limited to the display size. *)
            ( fst (budgeted (Display.size ()) (fun () -> readback_ctx ctx)),
              fst (budgeted (Display.size ()) (fun () -> readback_val ctx ety)) ) in
          let run =
            match origin with
            (* If the hole comes from an earlier time, we rewind to that time before displaying, so that the correct notations and names will be in scope. *)
            | Instant instant when origin <> Origin.current () ->
                Origin.rewind_command_then_undo instant
            (* Otherwise, we give up.  Normally this would only happen when it's from the current origin (e.g. being created right now in a file) anyway. *)
            | _ -> fun f -> f () in
          run @@ fun () ->
          let vars, names = Names.uniquify_vars (hole_vars termctx vars) in
          let names, ctx =
            unparse_ctx names (Modality.id (Termctx.ordered_mode ctx)) (Bwv.permute vars p) ctx
          in
          let ty = unparse names ty No.Interval.entire No.Interval.entire in
          pp_hole ctx (Wrap ty)
      | PModality m -> utf8string (Modality.to_string m)
      | Dump.Val tm -> Dump.value tm
      | Dump.DeepVal (tm, n) -> Dump.dvalue n tm
      | Dump.Head h -> Dump.head h
      | Dump.Binder b -> Dump.binder b
      | Dump.Term tm -> Dump.term tm
      | Dump.Env e -> Dump.env e
      | Dump.DeepEnv (e, n) -> Dump.denv n e
      | Dump.Check e -> Dump.check e
      | Dump.Apps e -> Dump.apps e
      | Dump.Entry e -> Dump.entry e
      | Dump.OrderedCtx e -> Dump.ordered_ctx e
      | Dump.Ctx e -> Dump.ctx e
      | _ -> fatal (Anomaly "unknown printable")

(* Hack to ensure the above code is executed. *)
let install () = ()
