open Bwd
open Util
open Modal
open Perhaps
open Tbwd
open Reporter
open Term
open Value
open Env
open Domvars
open Raw
open Dim
open Tctx
open Act
open Norm
open Equal
open Subtype
open Readback
open Degctx
open Printable
open Unact
open Asai.Range
include Status

module OracleData = struct
  type question = Ask : ('mode, 'a, 'b) Ctx.t * ('mode, kinetic) value -> question
  type answer = (unit, Code.t) Result.t
end

module Oracle = Query.Make (OracleData)

(* Check that a given value is a zero-dimensional non-modal type family (something where an indexed datatype could live) and return the length of its domain telescope (the number of indices).  Unfortunately I don't see an easy way to do this without essentially going through all the same steps of extending the context that we would do to check something at that type family.  *)
let rec typefam : type mode a b. (mode, a, b) Ctx.t -> (mode, kinetic) value -> int =
 fun ctx ty ->
  match view_type ~severity:Asai.Diagnostic.Error ty "typefam" with
  | Canonical (_, UU (_, n), _, _) -> (
      match D.compare n D.zero with
      | Eq -> 0
      | Neq -> fatal (Unimplemented "higher-dimensional datatypes"))
  | Canonical (_, Pi { x; filter; implicit = _; doms; cods }, _, tyargs) -> (
      let modality = Modality.filter_modality filter in
      (* In practice, these dimensions will always be zero also if the function succeeds, otherwise the eventual output would have to be higher-dimensional too.  But it doesn't hurt to be more general, and will require less change if we eventually implement higher-dimensional datatypes. *)
      match (D.compare (TubeOf.inst tyargs) (BindCube.dim cods), Modality.compare_id modality) with
      | Eq, Eq ->
          let newargs, newnfs = dom_vars ctx modality doms in
          let output = tyof_app cods tyargs filter newargs in
          let (Any_ctx newctx) =
            Ctx.variables_vis ctx (Modality.filter_idempotent filter) x newnfs in
          typefam newctx output + 1
      | Neq, _ -> fatal (Dimension_mismatch ("typefam", TubeOf.inst tyargs, CubeOf.dim doms))
      | _, Neq ->
          fatal
            (Modality_mismatch
               (`Internal, "indices of datatype", modality, Modality.id (Modality.tgt modality))))
  | _ -> fatal (Universe_expected (`Check, "datatype", PVal (ctx, ty)))

(* Given a multi-argument type family, and the type *of* that type family, both as values, and a context for them, compute the type of type families dependent *on* that family, as a term.  For example, if the arguments are

   x y z ↦ D x y z
   (x : A) (y : B x) (z : C x y) → Type

(as values), then the output will be

   (x : A) (y : B x) (z : C x y) (w : D x y z) → Type

(as a term).  However, although the indices of a datatype family themselves must be zero-dimensional, the type families involved here could be higher-dimensional, because they come from an *evaluation* of that datatype family which could be a higher-dimensional version of it.  In that case, the arguments are flattened out to a zero-dimensional family in the return value, so for instance if given

   x ⤇ B₂ x.2
   (x₀ : A₀) (x₁ : A₁) (x₂ : A₂ x₀ x₁) ⇒ Id Type (B₀ x₀) (B₁ x₁)

then the output will be

   (x₀ : A₀) (x₁ : A₁) (x₂ : A₂ x₀ x₁) (y₀ : B₀ x₀) (y₁ : B₁ x₁) (y₂ : B₂ x₂) → Type

In the modal case, there is a window modality, say μ : p → q, the inputs are at mode p, with all arguments NON-MODAL because in the context of use this is a datatype family with its indices, and indices cannot be modal.  However, the output is at mode q, depending modally on its arguments, since that is the motive of a match with window μ:

   (x :μ| A) (y :μ| B x) (z :μ| C x y) (w :μ| D x y z) → Type_q
   
   
*)
let rec motive_of_family : type dom window mode a b.
    (mode, a, b) Ctx.t ->
    (dom, window, mode) Modality.t ->
    (dom, kinetic) value ->
    (dom, kinetic) value ->
    (mode, b, kinetic) term =
 fun ctx window tm ty ->
  (* The motive's pi-type domains are window-modal, so their dimension filter is the (zero-dimensional) filter of the window modality. *)
  let filter = Modality.filter_zero window in
  (* First we define some auxiliary modules and traversal functions. *)
  let module S = struct
    type 'a suc = ('a, (window, D.zero) dim_entry) snoc
  end in
  let module F = struct
    type ('left, 'c, 'any) t =
      | Ftm :
          ('left, mode, window, dom, 'lw) plus_lock * (dom, 'lw, kinetic) term * implicitness
          -> ('left, 'c, 'any) t
  end in
  let module FCube = Icube (S) (F) in
  let module C = struct
    type 'b t = (mode, 'b) Ctx.any
  end in
  let module T = struct
    type 'c t = (mode, 'c, kinetic) term
  end in
  let module MC = FCube.Traverse (C) in
  let module MT = FCube.Traverse (T) in
  let folder : type left m any.
      (left, m, any) F.t ->
      (left, (window, D.zero) dim_entry) snoc T.t ->
      left T.t * (left, m, any) F.t =
   fun (Ftm (left_plus, dom, implicit)) cod ->
    ( Pi
        {
          x = singleton_variables D.zero (`Anon no_hints);
          filter;
          implicit;
          doms = Modal (window, left_plus, CubeOf.singleton dom);
          cods = CodCube.singleton (Cod (filter, cod));
        },
      Ftm (left_plus, dom, implicit) ) in
  (* The faces of a higher-dimensional index or datatype are flattened into separate domains of the motive.  As in a higher-dimensional abstraction, those for its boundary are implicit, and the one for the top face has the implicitness of the index (or is explicit, for the datatype itself). *)
  let builder : type left n m.
      implicitness ->
      n variables ->
      (n, dom Binding.t) CubeOf.t ->
      (m, n) sface ->
      left C.t ->
      (left, m, b) MC.fwrap_left =
   fun implicit x newnfs fa (Any_ctx ctx) ->
    let (Locked (plus_window, wctx)) = Ctx.lock ctx window in
    let v = CubeOf.find newnfs fa in
    let cv = readback_val wctx (Lazy.force (Binding.value v).ty) in
    let name =
      match find_variable fa x with
      | `Named _ as x -> x
      | `Anon _ -> `Anon (View.hints_of_ty (Lazy.force (Binding.value v).ty)) in
    let (Any_ctx newctx) =
      (* TODO: In the case of a cube variable, should we be annotating the variable names by their face somehow?  *)
      Ctx.variables_vis ctx filter (singleton_variables D.zero name) (CubeOf.singleton v) in
    let implicit =
      match is_id_sface fa with
      | Some _ -> implicit
      | None -> `Implicit in
    Fwrap (Ftm (plus_window, cv, implicit), Any_ctx newctx) in
  (* We start by inspecting the type of the family passed. *)
  match view_type ty "motive_of_family" with
  | Canonical (_, Pi { x; filter = ffilter; implicit; doms; cods }, ins, tyargs) -> (
      (* The type family itself must be non-modal (any modal window is carried separately). *)
      match Modality.compare_id (Modality.filter_modality ffilter) with
      | Neq -> fatal (Anomaly "modal family in motive_of_family")
      | Eq ->
          let Eq = eq_of_ins_zero ins in
          let newvars, newnfs = dom_vars ctx window doms in
          (* We extend the context, not by the cube of types of newnfs, but by its elements one at a time as singletons.  This is because we want eventually to construct a 0-dimensional pi-type.  As we go, we also read back these types and store them to later take the pi-type over.  Since they are all in different contexts, and we need to keep track of the type-indexed checked length of those contexts to ensure the later pis are well-typed, we use an indexed cube indexed over Tctxs. *)
          let (Wrap (newdoms, Any_ctx newctx)) =
            MC.build_left (CubeOf.dim newnfs)
              { build = (fun fa ctx -> builder implicit x newnfs fa ctx) }
              (Any_ctx ctx) in
          (* Now we recurse into the codomain of the pi-type, having applied the type family itself to the new variables we introduced. *)
          let newtm = apply_term tm ffilter newvars in
          let motive = motive_of_family newctx window newtm (tyof_app cods tyargs ffilter newvars) in
          (* Finally, we postprocess that result by adding the pi-type domains we computed for this argument. *)
          let motive, _ = MT.fold_map_right { foldmap = (fun _ x y -> folder x y) } newdoms motive in
          motive)
  | Canonical (_, UU _, _, tyargs) ->
      (* We've reached the end of the function domains in the type of our type family.  We thus have one more domain to abstract over: the datatype itself, which is now the *term* we were passed in this version, along with all its boundaries, which are the instantiation arguments of the universe it belongs to. *)
      let doms = TubeOf.plus_cube (val_of_norm_tube tyargs) (CubeOf.singleton tm) in
      let _, newnfs = dom_vars ctx window doms in
      let m = CubeOf.dim newnfs in
      let (Wrap (newdoms, _)) =
        MC.build_left m
          {
            build =
              (fun fa ctx ->
                builder `Explicit (singleton_variables m (`Anon no_hints)) newnfs fa ctx);
          }
          (Any_ctx ctx) in
      (* The result is a pi-type over all those domains, whose codomain is just the universe. *)
      let motive, _ =
        MT.fold_map_right
          { foldmap = (fun _ x y -> folder x y) }
          newdoms
          (UU (Ctx.mode ctx, D.zero)) in
      motive
  | _ -> fatal (Anomaly "non-family in motive_of_family")

(* Slurp up an entire application spine.  Returns the function, and all the arguments, where each argument is paired with the location of its application.  So spine "f x y" would return "f" (located) along with [(location of "f x", "x" (located)); (location of "f x y", "y" (located))]. *)
let spine : type a.
    a check located ->
    a check located
    * (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list =
 fun tm ->
  let rec spine tm args =
    match tm.value with
    | Synth (App (fn, arg, impl)) -> spine fn ((tm.loc, arg, impl) :: args)
    | _ -> (tm, args) in
  spine tm []

(* Pull all the actions off of a term and compose them. *)
let rec actions : type a. a check located option -> any_deg * a check located option =
 fun tm ->
  match tm with
  | Some { value = Synth (Act (_, s, tm)); _ } ->
      let Any_deg s', tm = actions tm in
      let (DegExt (_, _, ss')) = comp_deg_extending s' s in
      (Any_deg ss', tm)
  | _ -> (Any_deg (id_deg D.zero), tm)

(* Temporarily define a given head (constant or meta) to be a given value, in executing a callback.  If some parts of that value failed to typecheck, they are represented by Failed terms, so that anything that needs to inspect them fails silently, but the other parts can still be used. *)
let run_with_definition : type mode a c.
    (mode, a) potential_head -> (mode, a, potential) term -> (unit -> c) -> c =
 fun head tm f ->
  match head with
  (* We ignore the substituted dimension of the head, since this is really setting the *global* definition, which is not substituted. *)
  | Constant (c, mode, _) -> Global.with_definition c mode (`Defined tm) f
  | Meta (m, _) -> Global.with_meta_definition m tm f

(* Create a new unification metavariable in a given context, of a given type, returning it along with itself as a term in that context.  Its type is read back now, but its context is read back only if needed (see Global.Unifdata), and then not for display, since it is also used for internal purposes like comparing environments.  If [delayed], it can't be solved by unification, only released by a postponed constraint. *)
let new_unif : type mode a b.
    ?delayed:bool ->
    (mode, a, b) Ctx.t ->
    (mode, kinetic) value ->
    Asai.Range.t option ->
    Code.t option ->
    (mode, a, b, kinetic) Meta.t * (mode, b, kinetic) term =
 fun ?(delayed = false) ctx ty loc err ->
  let meta = Meta.make_unif (Ctx.mode ctx) (Ctx.raw_length ctx) (Ctx.tctx ctx) in
  let unif : (mode, b, kinetic) term option ref = ref None in
  let ty = readback_val ctx ty in
  (* The context is forced by whatever first needs it, which may be readback for display, such as when printing an error message that mentions the metavariable, or readback of the solution of another unification metavariable.  Since the result is cached, and must be an ordinary readback, we set the readback mode explicitly rather than inheriting it from the place where it is forced. *)
  let termctx =
    lazy
      ( Readback.Displaying.run ~env:false @@ fun () ->
        Readback.Unifying.run ~env:None @@ fun () -> readback_ctx ctx ) in
  Global.add_unif meta unif ~ctx ~ty ~termctx ~loc
    ~err:(Option.value err ~default:Code.Unsolved_unification_meta)
    ~delayed;
  (meta, Meta (meta, Unif_meta unif, Kinetic))

let make_unif : type mode a b.
    (mode, a, b) Ctx.t ->
    (mode, kinetic) value ->
    Asai.Range.t option ->
    Code.t option ->
    (mode, b, kinetic) term =
 fun ctx ty loc err -> snd (new_unif ctx ty loc err)

(* The kinetic term underlying a term that was checked or synthesized with some status, if it is kinetic or the realization of one. *)
let kinetic_of : type mode b s.
    (mode, b, s) status -> (mode, b, s) term -> (mode, b, kinetic) term option =
 fun status tm ->
  match (status, tm) with
  | Kinetic, _ -> Some tm
  | Potential _, Realize tm -> Some tm
  | Potential _, _ -> None

(* A "checkable branch" stores all the information about a branch in a match, both that coming from what the user wrote in the match and what is stored as properties of the datatype.  The constructor's argument types and output are stored together as its function-type "ty" (as in a Value.dataconstr); the argument variables are introduced, and the type indices of this branch read off, by ext_pi at typechecking time.  *)
type (_, _, _) checkable_branch =
  | Checkable_branch : {
      xs : ('a, 'c, 'ac) Patternvars.t;
      (* If the body is None, that means the user omitted this branch.  (That might be ok, if it can be refuted by a pattern variable belonging to an empty type.) *)
      body : 'ac check located option;
      env : ('mode, 'm, 'b) env;
      ty : ('mode, 'b, kinetic) term;
    }
      -> ('mode, 'a, 'm) checkable_branch

(* A "synthable branch" is similar, but records the fact that the user gave a synthesizing term.  *)
type (_, _, _) synthable_branch =
  | Synthable_branch : {
      xs : ('a, 'c, 'ac) Patternvars.t;
      body : 'ac synth located;
      env : ('mode, 'm, 'b) env;
      ty : ('mode, 'b, kinetic) term;
    }
      -> ('mode, 'a, 'm) synthable_branch

(* Each argument of a constructor binds a cube of variables in a match, whose dimension is that of the match filtered by the composite of the window modality and the modality of the argument (as in Domvars.ext_pi).  We record the number of faces of that cube, along with whether the argument is implicit, reading them off the constructor's stored function-type. *)
let rec pattern_args : type dom window mode m a.
    (dom, window, mode) Modality.t -> m D.t -> (dom, a, kinetic) term -> (implicitness * int) list =
 fun window m ty ->
  match ty with
  | Pi { x = _; filter; implicit; doms = Modal (annotation, _, _); cods } -> (
      match D.compare_zero (CodCube.dim cods) with
      (* Only the readback of a higher-dimensionally degenerated datatype, which is for display, stores a higher-dimensional function-type as the type of a constructor. *)
      | Pos _ -> fatal (Anomaly "higher-dimensional function-type of a constructor in a match")
      | Zero ->
          let Eq = Modality.filter_uniq filter (Modality.filter_zero annotation) in
          let (Cod (cfilter, cod)) = CodCube.find_top cods in
          let Eq = Modality.filter_uniq cfilter (Modality.filter_zero annotation) in
          let (Comp wx) = Modality.comp annotation in
          let modality = Modality.comp_out window wx in
          let (Has_filter f) = Modality.filter modality m in
          let faces = ref 0 in
          CubeOf.iter_faces (Modality.filtered m f) { it = (fun _ -> incr faces) };
          (implicit, !faces) :: pattern_args window m cod)
  | _ -> []

(* Group the pattern variables of a branch, as written by the user, into the pattern variables of the arguments of the constructor, as for the arguments of a function application.  An explicit argument takes the next variable that isn't in braces, along with any in braces before it, which name the faces of its boundary.  An implicit argument can be bound by a single cube variable in braces, or skipped by a dot or omitted (if the next variable isn't in braces), in which case it is bound invisibly.  But in a higher-dimensional match with the non-cube abstraction ↦, every visible variable is named face by face, so if an implicit argument isn't skipped or omitted, it takes a variable in braces for each face of its cube.  If the number of variables is wrong, we return the number of extra ones (positive) or missing explicit ones (negative); and we also report a dot that doesn't skip an implicit argument. *)
type (_, _) grouped_patternvars =
  | Grouped : ('a, 'c, 'ab) Patternvars.t -> ('a, 'ab) grouped_patternvars

type (_, _) pattern_boundary =
  | Pattern_boundary :
      ('a, 'c Fwn.suc, 'ac) Namevec.t * ('ac, 'ab) Patternitems.t
      -> ('a, 'ab) pattern_boundary

(* Some variables in braces followed by one that isn't, if there is one. *)
let rec take_pattern_boundary : type a ab. (a, ab) Patternitems.t -> (a, ab) pattern_boundary option
    = function
  | [] | Dot _ -> None
  | (`Plain, x) :: rest -> Some (Pattern_boundary ([ x ], rest))
  | (`Braced, x) :: rest -> (
      match take_pattern_boundary rest with
      | Some (Pattern_boundary (ns, rest)) -> Some (Pattern_boundary (x :: ns, rest))
      | None -> None)

(* The first variable in braces, followed by up to n-1 more of them. *)
let rec take_braced : type a ab. int -> (a, ab) Patternitems.t -> (a, ab) pattern_boundary option =
 fun n items ->
  match items with
  | (`Braced, x) :: rest when n > 1 -> (
      match take_braced (n - 1) rest with
      | Some (Pattern_boundary (ns, rest)) -> Some (Pattern_boundary (x :: ns, rest))
      | None -> Some (Pattern_boundary ([ x ], rest)))
  | (`Braced, x) :: rest -> Some (Pattern_boundary ([ x ], rest))
  | _ -> None

let rec count_patternitems : type a ab. (a, ab) Patternitems.t -> int = function
  | [] -> 0
  | _ :: xs -> 1 + count_patternitems xs
  | Dot (_, xs) -> 1 + count_patternitems xs

let rec group_patternvars : type a ab.
    faces:bool ->
    (implicitness * int) list ->
    (a, ab) Patternitems.t ->
    ((a, ab) grouped_patternvars, [ `Count of int | `Dot of Asai.Range.t option ]) Result.t =
 fun ~faces args items ->
  let cons x = Result.map (fun (Grouped xs) -> Grouped (x :: xs)) in
  match (args, items) with
  | [], [] -> Ok (Grouped [])
  | [], _ -> Error (`Count (count_patternitems items))
  | (`Implicit, _) :: args, Dot (_, items) ->
      cons (Hidden None) (group_patternvars ~faces args items)
  | (`Explicit, _) :: _, Dot (loc, _) -> Error (`Dot loc)
  | (`Implicit, n) :: args, (`Braced, _) :: _ when faces -> (
      match take_braced n items with
      | Some (Pattern_boundary (ns, items)) ->
          cons (Boundary (`Implicit, ns)) (group_patternvars ~faces args items)
      | None -> fatal (Anomaly "no braced variable"))
  | (`Implicit, _) :: args, (`Braced, x) :: items ->
      let named =
        match x.value with
        | Some _ -> `Named
        | None -> `Anonymous in
      cons (Implicit (x.value, named)) (group_patternvars ~faces args items)
  | (`Implicit, _) :: args, _ -> cons (Hidden None) (group_patternvars ~faces args items)
  | (`Explicit, n) :: args, _ -> (
      match take_pattern_boundary items with
      | None -> Error (`Count (-(1 + List.length (List.filter (fun (i, _) -> i = `Explicit) args))))
      (* In a higher-dimensional match with ↦, an explicit argument whose cube has only one face (because it is modally filtered down to dimension zero) is named face by face by a single variable. *)
      | Some (Pattern_boundary ([ x ], items)) when faces && n = 1 ->
          cons (Boundary (`Explicit, [ x ])) (group_patternvars ~faces args items)
      | Some (Pattern_boundary ([ x ], items)) ->
          cons (Cube x.value) (group_patternvars ~faces args items)
      | Some (Pattern_boundary ((_ :: _ :: _ as ns), items)) ->
          cons (Boundary (`Explicit, ns)) (group_patternvars ~faces args items))

(* If the constructor failed, we treat all the pattern variables as ordinary arguments, since the branch will fail dependently anyway. *)
let rec ungrouped_patternvars : type a ab. (a, ab) Patternitems.t -> (a, ab) grouped_patternvars =
  function
  | [] -> Grouped []
  | (_, x) :: xs ->
      let (Grouped xs) = ungrouped_patternvars xs in
      Grouped (Cube x.value :: xs)
  | Dot (_, xs) ->
      let (Grouped xs) = ungrouped_patternvars xs in
      Grouped (Hidden None :: xs)

(* This preprocesssing step pairs each user-provided branch with the corresponding constructor information from the datatype.  Curiously, the only mode parameter that appears here is the *source* of the window modality, i.e. the mode at which the datatype and discriminee live. *)
let merge_branches : type hmode dom window mode a m.
    (hmode, kinetic) head ->
    (dom, window, mode) Modality.t ->
    (Constr.t, a branch) Abwd.t ->
    (Constr.t, (dom, m) Value.dataconstr) Abwd.t ->
    (Constr.t * (dom, a, m) checkable_branch) list =
 fun head window user_branches data_constrs ->
  let user_branches, leftovers =
    Bwd.fold_left
      (fun ((userbrs, databrs) :
             (Constr.t, (dom, a, m) checkable_branch) Abwd.t
             * (Constr.t, (dom, m) Value.dataconstr) Abwd.t)
           (constr, Branch ({ value = items; loc }, cube, body)) ->
        (* We check at the preprocessing stage that there are no duplicate constructors in the match.  A duplicate branch, or one for a constructor that the datatype doesn't have, is reported and ignored, so that the other branches can still be checked. *)
        if Abwd.mem constr userbrs then (
          mortal ?loc (Duplicate_constructor_in_match constr);
          (userbrs, databrs))
        else
          let databrs, databr = Abwd.extract constr databrs in
          match databr with
          | None ->
              mortal ?loc (No_such_constructor_in_match (phead head, constr));
              (userbrs, databrs)
          | Some (Value.Dataconstr { env; ty; fnty = _ }) ->
              (* We also check during preprocessing that the user has supplied the right number of pattern variable arguments to the constructor, which is the constructor's arity (the pi-depth of its stored function-type), grouping them according to which arguments are implicit.  But if the constructor failed to typecheck, it has no known arity, and the branch will fail dependently when it is checked.  If the number is wrong, we report it and treat the branch like one for a constructor that failed, so that it fails dependently too. *)
              let grouped =
                if is_failed ty then Ok (ungrouped_patternvars items)
                else
                  let faces =
                    match (cube, D.compare_zero (dim_env env)) with
                    | `Normal _, Pos _ -> true
                    | _ -> false in
                  group_patternvars ~faces (pattern_args window (dim_env env) ty) items in
              let Grouped xs, ty, grouped =
                match grouped with
                | Ok xs -> (xs, ty, true)
                | Error (`Count n) ->
                    mortal ?loc (Wrong_number_of_arguments_to_pattern (constr, n));
                    (ungrouped_patternvars items, Term.Failed Kinetic, false)
                | Error (`Dot dotloc) ->
                    mortal ?loc:dotloc Invalid_dot_pattern;
                    (ungrouped_patternvars items, Term.Failed Kinetic, false) in
              (* Check that the abstraction symbol matches the dimension of the discriminee.  A non-cube abstraction ↦ is allowed in a higher-dimensional match as long as none of the pattern variables it binds is a cube variable, i.e. all of them come with explicit boundaries.  If it is wrong, the branch can still be checked, since the variables it binds are determined by the constructor. *)
              (match (cube, D.compare_zero (dim_env env)) with
              | `Normal loc, Pos _ ->
                  if grouped && not (Patternvars.all_boundary xs) then
                    mortal ?loc (Noncube_abstraction_in_higher_dimensional_match (dim_env env))
              | `Normal _, Zero -> ()
              (* Cube abstractions ⤇ can be used with 0-dimensional discriminees if they're generated as part of a multiple/deep match clause that also includes some higher discriminess.  We check for errors in that when the outer match finishes. *)
              | `Cube _, Zero -> ()
              | `Cube bs, Pos _ -> List.iter (fun b -> b.value := true) bs);
              let br = Checkable_branch { xs; body = Some body; env; ty } in
              (Snoc (userbrs, (constr, br)), databrs))
      (Bwd.Emp, data_constrs) user_branches in
  (* If there are any constructors in the datatype left over that the user didn't supply branches for, we add them to the list at the end.  They will be tested for refutability. *)
  Bwd.prepend user_branches
    (Bwd_extra.to_list_map
       (fun (c, Value.Dataconstr { env; ty; fnty = _ }) ->
         let (Wrap arity) = if is_failed ty then Fwn.Wrap Zero else pi_arity ty in
         let (Bplus plus_args) = Raw.Indexed.bplus arity in
         let xs = Patternvars.none plus_args in
         (c, Checkable_branch { xs; body = None; env; ty }))
       leftovers)

(* The output of checking a telescope includes an extended context. *)
type (_, _, _, _, _) checked_tel =
  | Checked_tel :
      ('mode, 'b, 'c, 'bc) Telescope.t * ('mode, 'ac, 'bc) Ctx.t
      -> ('mode, 'a, 'b, 'c, 'ac) checked_tel

(* The previous entry of a telescope being checked, for the following entries that share its type (see Raw.Same): its modality, its checked type in the context locked by that modality, and that type evaluated.  If it failed to typecheck, the checked type is Failed and the evaluated one is a failed type. *)
(* When checking a sequence of instantiated higher pi-types (see Raw.InstHigherPi), the primary domain of the previous one, in case the next one shares its type: its modality, evaluated type, location, and implicitness, and whether it was the only domain of its pi-type, since otherwise it can't be shared. *)
type _ inst_prev =
  | Inst_prev : {
      modality : ('dom, 'modality, 'mode) Modality.t;
      edom : ('dom, kinetic) value;
      loc : Asai.Range.t option;
      implicit : implicitness;
      single : bool;
    }
      -> 'mode inst_prev

type (_, _) tel_prev =
  | Tel_prev :
      implicitness
      * ('dom, 'modality, 'mode) Modality.t
      * ('b, 'mode, 'modality, 'dom, 'bm) plus_lock
      * ('dom, 'bm, kinetic) term
      * ('dom, kinetic) value
      -> ('mode, 'b) tel_prev

(* The output of checking the clauses of a let-only of dimension 'k: the term and value environments of the bound terms in the ambient context of checked length 'b, and the context of the body, of raw length 'e. *)
type (_, _, _, _) checked_letonly_clauses =
  | Checked_letonly_clauses :
      ('mode, 'b, 'k, 'eb) Term.env * ('mode, 'k, 'eb) Value.env * ('mode, 'e, 'eb) Ctx.t
      -> ('mode, 'b, 'k, 'e) checked_letonly_clauses

(* The checked type of a let-only variable: an uninstantiated type of some dimension 'n, together with the instantiation arguments of its own type, which is a fully instantiated n-dimensional universe. *)
type (_, _) letonly_type =
  | Letonly_type :
      ('mode, 'b, kinetic) term * (D.zero, 'n, 'n, 'mode normal) TubeOf.t
      -> ('mode, 'b) letonly_type

(* A metavariable bound by a let-rec.  All the metavariables in a let-rec block live in the context 'b in which it occurs, where we also store the type of each, along with the name of its variable.  We don't store the values of the metavariables and their types, since they change as the metavariables get defined. *)
type (_, _) letrec_meta =
  | Letrec_meta : {
      name : string option;
      meta : ('mode, 'x, 'b, potential) Meta.t;
      ty : ('mode, 'b, kinetic) term;
    }
      -> ('mode, 'b) letrec_meta

(* The context in which the body of a let-rec is checked, with its variables let-bound to their metavariables, and a function wrapping a term in that context in the corresponding let-bindings. *)
type (_, _, _, _) letrec_body_ctx =
  | Letrec_body_ctx :
      ('mode, 'ac, 'bc) Ctx.t * (('mode, 'bc, 's) term -> ('mode, 'b, 's) term)
      -> ('mode, 'ac, 'b, 's) letrec_body_ctx

(* In HOTT mode, the user isn't allowed to define gel-types, so we bail out at typechecking time if we detect one.  But in parametricity mode, and when bootstrapping the definition of glue, we set this flag to true. *)
let gel_ok = ref false

(* The self variable of a codatatype or record type belongs to the codatatype-so-far, but it is annotated by a modality that varies from field to field: the left adjoint of the field's adjunction (the identity for an ordinary field).  Since that annotation is recorded in the variable itself, with_codata_so_far hands its continuation this polymorphic function to create the self variable at whatever annotation the field in question requires. *)
type (_, _) self_vars =
  | Self_vars : {
      self :
        'f 'g 'gmode.
        ('mode, 'f, 'g, 'gmode) Modalcell.adjunction -> ('n, 'mode Ctx.Binding.t) CubeOf.t;
    }
      -> ('mode, 'n) self_vars

(* Polymorphic callback for computing the motive of a non-refining match.  See check_branches for general explanation.  (For thought: instead of callbacks that use an existential type wrapped in a GADT, this could perhaps also be modeled using multiple classes that implement the same interface, and that might be more ergonomic.) *)
type (_, _, _, _, _) match_motive =
  | Motive : {
      (* GIVEN *)
      get :
        'm.
        (* the dimension of the match, *)
        'm D.t ->
        (* the list of branches remaining to be typechecked, and *)
        (Constr.t * ('dom, 'a, 'm) checkable_branch) list ->
        (* the datatype family, applied to its parameters but not its indices, *)
        ('dom, kinetic) lazy_eval ->
        (* RETURN *)
        (* the motive of the match (or failure) -- note this is an abstract type, only unpackable by "use" below. *)
        'motive option
        (* a map of branches that were typechecked in the process of looking for the motive *)
        * ('mode, 'b, 'm) Term.branch Constr.Map.t
        (* and a list of branches that haven't yet been typechecked. *)
        * (Constr.t * ('dom, 'a, 'm) checkable_branch) list;
      (* GIVEN *)
      use :
        'm 'ij.
        (* a match motive, which can only have been computed by "get" above *)
        'motive ->
        (* the constructor labeling a particular branch *)
        Constr.t ->
        (* the dimension of the match *)
        'm D.t ->
        (* a vector of the type indices in this branch, as read off from the output type of the constructor's function-type after introducing the pattern variables *)
        (('m, 'dom normal) CubeOf.t, 'ij) Vec.t ->
        (* The new pattern variables as values, along with their boundaries. *)
        ('m, 'dom, kinetic) modal_value_cube list ->
        (* RETURN the actual motive type against which to typecheck this branch. *)
        ('mode, kinetic) value;
      (* GIVEN *)
      return :
        'm 'mn 'ij.
        (* the values of the datatype indices at the discriminee *)
        (('m, 'dom normal) CubeOf.t, 'ij) Vec.t ->
        (* the instantiation arguments of the datatype at the discriminee *)
        (D.zero, 'mn, 'mn, 'dom normal) TubeOf.t ->
        (* the match motive, as computed by "get" above *)
        'motive ->
        (* RETURN the type of the match term, i.e. the motive evaluated (if it is dependent) at these indices, boundary, and the discriminee itself.  (The discriminee doesn't have to be passed as an argument to this callback explicitly because it is available when the callback is defined as a closure.)  *)
        ('mode, kinetic) value;
      (* GIVEN *)
      motive_term :
        (* a match motive *)
        'motive ->
        (* RETURN the checked term of an explicit motive supplied by the user, if any.  This is stored in the Match so that it can be displayed with its "return" clause; other matches store None. *)
        ('mode, 'b, kinetic) term option;
    }
      -> ('dom, 'window, 'mode, 'a, 'b) match_motive

(* Get a window modality if one was supplied, defaulting to the identity if not. *)
let get_window mode = function
  | Some w -> (
      match Modality.of_name_tgt mode w.value with
      | Error e -> modality_fatal "checking let-in" (e :> modality_error)
      | Ok w -> w)
  | None -> Wrap (Modality.id mode)

(* The window modality with which to synthesize a discriminee being refuted.  This is the one supplied, if any.  Otherwise, an unlocked variable is synthesized under its own modality, just as a variable match against it would be, so that a modal variable (such as a pattern variable bound to a modal constructor argument, or a variable let-bound to a discriminee with a window) can be refuted without a key. *)
let refutation_window : type mode a b.
    (mode, a, b) Ctx.t ->
    a synth located ->
    string located list located option ->
    mode Modality.src_wrapped =
 fun ctx tm window_name ->
  match (window_name, tm.value) with
  | None, Var ix -> (
      match Ctx.lookup ctx ix with
      | Found (Lookup { modality; plus = Plus_with_locks (comp, locks); _ }) -> (
          match (comp, locks) with
          | Zero, Zero _ -> Wrap modality
          | _ -> get_window (Ctx.mode ctx) None)
      | Aliased _ -> get_window (Ctx.mode ctx) None)
  | _ -> get_window (Ctx.mode ctx) window_name

(* Refuting a discriminee is matching against it with no branches, so the window it is refuted under must be one that a match against an empty datatype could use.  The datatype, being empty, is nonrecursive and not single-constructor, so check_window_transparency's condition comes down to this. *)
let refuting_window : type dom window mode. (dom, window, mode) Modality.t -> bool =
 fun mu ->
  match Modality.compare_id mu with
  | Eq -> true
  | Neq -> Modality.pellucid mu || Modality.transparent mu

(* Resolve the recursion verdict of a datatype by chasing the recorded verdicts of any blocking metavariables through Global, just as evaluation of a term containing metavariables consults their definitions.  A hole that has been solved has the verdict of its solution recorded; a still-unsolved hole remains unknown (and is treated conservatively as recursive by the window check, but nothing is cached, so a later check after solving it can succeed). *)
let rec chase_recursion : Positivity.recursion -> [ `Nonrecursive | `Recursive | `Unknown ] =
  function
  | `Nonrecursive -> `Nonrecursive
  | `Recursive -> `Recursive
  | `Unknown ms ->
      Meta.WrapSet.fold
        (fun (Meta.Wrap m) acc ->
          match acc with
          | `Recursive -> `Recursive
          | `Nonrecursive | `Unknown -> (
              let (df : _ Metadef.t) = Global.find_meta m in
              match df.tm with
              | `Defined _ -> (
                  match (chase_recursion df.recursion, acc) with
                  | `Recursive, _ | _, `Recursive -> `Recursive
                  | `Unknown, _ | _, `Unknown -> `Unknown
                  | `Nonrecursive, `Nonrecursive -> `Nonrecursive)
              | `Axiom | `Undefined -> `Unknown))
        ms `Nonrecursive

(* The identity window modality is always allowed; we special-case that so that mode theories don't have to worry about explicitly marking it as pellucid.  A window modality is always allowed if it is pellucid.  Otherwise, the datatype being matched against must have no recursive constructors, and the modality must be transparent, unless the datatype also has exactly one constructor, in which case translucent suffices. *)
let check_window_transparency : type dom window mode k a.
    (dom, window, mode) Modality.t -> (k, a) Abwd.t -> Positivity.recursion -> unit =
 fun window constrs recursive ->
  match Modality.compare_id window with
  | Eq -> ()
  | Neq -> (
      if Modality.pellucid window then ()
      else
        let single =
          match Abwd.bindings constrs with
          | [ _ ] -> true
          | _ -> false in
        match chase_recursion recursive with
        | `Nonrecursive when Modality.transparent window || (single && Modality.translucent window)
          -> ()
        | r -> fatal (Nontransparent_window_modality (window, single, r)))

(* Report every constructor of a datatype as missing from an empty match that failed to refute anything, as a non-empty match would report each constructor it lacks. *)
let missing_constructors : type a b. (Constr.t, a) Abwd.t -> b =
 fun constrs ->
  match constrs with
  | Emp -> fatal (Anomaly "no constructors to report missing")
  | Snoc _ ->
      Mbwd.miter (fun [ (c, _) ] -> mortal (Missing_constructor_in_match c)) [ constrs ];
      fatal (Fatalize "missing_constructors")

(* Whether a let-bound value contains a case tree construct, so that it must be bound to a metavariable (see synth_or_check_let).  This is decided syntactically by following exactly the subterms to which checking passes on the status of the term being checked: those of constructs that can be either case trees or ordinary terms, such as the bodies of abstractions, the components of tuples, ascribed terms, and the bodies of let-bindings.  A construct that can only be a case tree, such as a match or comatch, means yes; a construct that checks its subterms as ordinary terms, such as an application or a constructor, means no for that subterm.  It should agree with the checker: if it says no, then checking the value as a kinetic term never encounters a case tree construct.  (If it did, the construct would be treated like any other case tree construct in a kinetic term, i.e. bound to a metavariable of its own with a hint (see kinetic_of_potential), which is correct but not what the user would expect for a let-bound value.) *)
let rec check_has_case_tree : type a. a check -> bool = function
  | Synth stm -> synth_has_case_tree stm
  | Lam { body; _ } -> check_has_case_tree body.value
  | Struct (Eta, fields) ->
      Abwd.fold (fun _ (_, tm) found -> found || check_has_case_tree tm.value) fields false
  | Struct (Noeta, _) | Empty_co_match | Refute _ | Data _ | Codata _ | Record _ | SelfRecord _ ->
      true
  | Realize tm -> check_has_case_tree tm
  | Weaken (tm, _) -> check_has_case_tree tm
  | First alts -> List.exists (fun (_, tm, _) -> check_has_case_tree tm) alts
  | Constr _ | Numeral _ | Hole _ | Unif _ | Oracle _ -> false
  | Embed _ -> .

and synth_has_case_tree : type a. a synth -> bool = function
  | Match _ -> true
  (* The bound values of nested lets are checked separately, as their own let-bindings; only their bodies inherit the status. *)
  | Let (_, _, _, body) -> check_has_case_tree body.value
  | Letrec (_, _, body) -> check_has_case_tree body.value
  | Asc (tm, _) -> check_has_case_tree tm.value
  | AscLam (_, _, _, _, body) -> synth_has_case_tree body.value
  | SFirst (alts, arg) ->
      List.exists (fun (_, stm, _) -> synth_has_case_tree stm) alts
      || Option.fold ~none:false ~some:synth_has_case_tree arg
  | Var _
  | Const _
  | Field _
  | Key _
  | Pi _
  | HigherPi _
  | InstHigherPi _
  | App _
  | UU _
  | Letonly _
  | Act _
  | Fail _
  | Calc _ -> false

(* Whether a term that is syntactically synthesizing has all the synthesizing subterms that it needs in order to actually synthesize.  This is used to decide up front, without backtracking, whether to synthesize a term or check it.  It's only syntactic, so a term may of course still fail to synthesize for other reasons, such as a failure in typechecking one of its subterms. *)
let rec synth_has_synth : type a. a synth -> bool = function
  | Var _ | Const _ | UU _ | Pi _ | InstHigherPi _ | Asc _ | Fail _ -> true
  | Field (tm, _, _) | Key (tm, _) -> synth_has_synth tm.value
  | HigherPi (_, _, _, dom, cod) -> synth_has_synth dom.value && synth_has_synth cod.value
  | AscLam (_, _, _, _, body) -> synth_has_synth body.value
  | App (fn, _, _) -> head_has_synth fn.value
  | Let (_, _, v, body) -> synth_has_synth v.value && check_has_synth body.value
  | Letrec (_, _, body) -> check_has_synth body.value
  | Letonly (_, _, body) -> synth_has_synth body.value
  | Act (_, _, Some x) -> check_has_synth x.value
  | Act (_, _, None) -> false
  | Match { tm; sort = `Explicit _; _ } -> synth_has_synth tm.value
  | Match { tm; branches; _ } ->
      synth_has_synth tm.value
      && Bwd.exists (fun (_, Branch (_, _, body)) -> check_has_synth body.value) branches
  | SFirst (alts, _) -> List.exists (fun (_, tm, _) -> synth_has_synth tm) alts
  | Calc (x, _) -> synth_has_synth x.value

and check_has_synth : type a. a check -> bool = function
  | Synth tm -> synth_has_synth tm
  | _ -> false

(* The head of an application can also be a degeneracy of a placeholder, if it is one for types (see synth_or_check_apps). *)
and head_has_synth : type a. a check -> bool = function
  | Synth (Act (str, _, None)) -> is_type_deg_name str.value
  | Synth (Act (_, _, Some x)) -> head_has_synth x.value
  | tm -> check_has_synth tm

(* Check a term or case tree (depending on the energy: terms are kinetic, case trees are potential). *)
(* Before deciding that a comparison is stuck, we retry any postponed constraints that have been woken, since they might solve the metavariables it is stuck on, and if so we compare again.  This is a safe point for retrying, since it is in the typechecker rather than inside another comparison. *)
let retrying (compare : unit -> unit Err.t) : unit Err.t =
  match compare () with
  | Error (Stuck _) when Global.retry_postponed () -> compare ()
  | result -> result

(* Similarly, before deciding that a value is stuck on a metavariable, we retry any woken postponed constraints, and if so we look again. *)
let stuck_after_retry : type mode. (mode, kinetic) value -> bool =
 fun v ->
  let stuck () = Option.is_some (blocker_of (view_term v)) in
  stuck () && ((not (Global.retry_postponed ())) || stuck ())

(* Some comparisons only validate something the user wrote that doesn't affect the elaborated term, such as an ascribed domain or a supplied boundary.  If one is stuck, we can go on without it, so we postpone it, reporting the mismatch if it turns out to fail, or that it is undetermined if it never gets decided. *)
let validate ?loc (compare : unit -> unit Err.t) ~(mismatch : Unequal.t -> Code.t)
    ~(undetermined : Unequal.t -> Code.t) : unit =
  match retrying compare with
  | Ok () -> ()
  | Error (Unequal why) -> fatal ?loc (mismatch why)
  | Error (Stuck (why, blockers)) ->
      let last = ref why in
      let attempt () =
        match compare () with
        | Ok () -> `Done
        | Error (Stuck (why, blockers)) ->
            last := why;
            `Stuck blockers
        | Error (Unequal why) ->
            mortal ?loc (mismatch why);
            `Done in
      Global.postpone ~blockers ~attempt ~report:(fun () -> mortal ?loc (undetermined !last))

(* Retry any woken postponed constraints before inspecting a value that is stuck, so that a decision based on it can use what they solve. *)
let retry_if_stuck : type mode. (mode, kinetic) value -> unit =
 fun v -> ignore (stuck_after_retry v)

let rec check : type mode a b s.
    (mode, b, s) status ->
    (mode, a, b) Ctx.t ->
    a check located ->
    (mode, kinetic) value ->
    (mode, b, s) term =
 fun status ctx tm ty ->
  let go () : (mode, b, s) term =
    (* If the "type" is not a type here, or not fully instantiated, that's a user error, not a bug. *)
    let severity = Asai.Diagnostic.Error in
    match (tm.value, status) with
    (* A term that can only be checked against a type of a particular shape, such as an abstraction against a function-type, can't be checked yet if the type is stuck on an unsolved unification metavariable.  Then we postpone checking it, using a delayed metavariable in its place. *)
    | (Lam _ | Struct (Eta, _) | Constr _ | Numeral _), Kinetic when stuck_after_retry ty ->
        postpone_check ctx tm ty
    (* A Let is a "synthesizing" term so that it *can* synthesize, but in checking position it checks instead. *)
    | Synth (Let (x, modality, v, body)), _ ->
        let clet, Not_some = synth_or_check_let status ctx x modality v body (Some ty) in
        clet
    | Synth (Letrec (vtys, vs, body)), _ ->
        let clet, Not_some = synth_or_check_letrec status ctx vtys vs body (Some ty) in
        clet
    | Synth (Act (str, fa, x) as stm), _ -> (
        (* An action can always synthesize, but can usually also check. *)
        match (perm_of_deg fa, x) with
        | Some pfa, x -> (
            (* It can check if its degeneracy is a pure permutation, since then the type of the argument can be inferred by applying the inverse permutation to the ambient type.  Unlike the type, the argument isn't determined by this, so if it is a placeholder then it is an ordinary placeholder for a term, i.e. a unification metavariable. *)
            let x = Option.value x ~default:(locate_opt tm.loc (Unif None)) in
            let fainv = deg_of_perm (perm_inv pfa) in
            match
              Reporter.try_with ~fatal:(fun d ->
                  (* If the user has given a symmetrized term that synthesizes but doesn't match the checking type, we want the error reported to be Unequal_synthesized_type.  So we fall back to synthesizing if the checking type doesn't symmetrize.  *)
                  match d.message with
                  | Low_dimensional_argument_of_degeneracy _ -> Error d
                  | _ -> fatal_diagnostic d)
              @@ fun () ->
              Ok
                (gact_ty None ty fainv ~err:(low_dim_arg_err str.value)
                   (Modalcell.id2 (Ctx.mode ctx)))
            with
            | Error nosynth ->
                (* However, if the given term *doesn't* synthesize, we want to report the low-dimensional error, so we pass that diagnostic on. *)
                check_of_synth ~nosynth status ctx stm tm.loc ty
            | Ok ty_fainv ->
                (* A pure permutation is never locking.  *)
                let cx = check Kinetic ctx x ty_fainv in
                realize status
                  (Term.Act
                     ( Kinetic,
                       cx,
                       fa,
                       (sort_of_ty ctx (view_type ty "checking act"), canonical_head cx) )))
        | None, _ -> (
            (* It can also check if it is *not* a permutation and the arity is positive, since then we can extract the needed type of its argument from the boundary of the type it is checking against. *)
            let (Full_tube tyargs) = get_tyargs ty "type of checking degeneracy" in
            match D.factor (TubeOf.inst tyargs) (dom_deg fa) with
            | None ->
                (* Again, in this case, if the term synthesizes, we want the error reported to be Unequal_synthesized_type.  So we fall back to synthesizing if the checking type doesn't symmetrize, reporting the low-dimensional error in case of a failure to synthesize. *)
                let nosynth =
                  diagnostic
                    ((low_dim_ty_err str.value).make ~got:(TubeOf.inst tyargs) ~needed:(dom_deg fa))
                in
                check_of_synth ~nosynth status ctx stm tm.loc ty
            | Some (Factor nk) -> (
                let (Plus mk) = D.plus (D.plus_right nk) in
                let fa = deg_plus fa mk nk in
                (* If the arity is zero, or if parametricity is external (since they we'd have to un-key the boundary somehow to get the term to degenerate), we just give up and try to synthesize. *)
                match (section_of_deg fa, Endpoints.internal ()) with
                | None, _ | Some _, false -> check_of_synth status ctx stm tm.loc ty
                | Some (Face (fs, fp)), true -> (
                    match pface_of_sface fs with
                    | `Id _ ->
                        fatal (Anomaly "non-permutation degeneracy doesn't have a proper section")
                    | `Proper fs ->
                        if not (Modal.Mode.allows_deg (Ctx.mode ctx) fa) then
                          fatal (Nonparametric_mode_degeneracy (str.value, Ctx.mode ctx));
                        let arg = TubeOf.find tyargs fs in
                        let sxty = arg.ty in
                        let xty =
                          gact_ty
                            ~err:(anomaly_dim_err "dimension confusion in checking degeneracy")
                            None (Lazy.force sxty) (deg_of_perm fp)
                            (Modalcell.id2 (Ctx.mode ctx)) in
                        let cx, xloc =
                          match x with
                          | Some x -> (check Kinetic ctx x xty, x.loc)
                          | None -> (readback_nf ctx arg, None) in
                        (* We also have to check that the rest of the output type is correct. *)
                        let ex = eval_term (Ctx.env ctx) cx in
                        let sty =
                          with_loc xloc @@ fun () ->
                          act_ty ex xty fa ~err:(low_dim_arg_err str.value)
                            (Modalcell.id2 (Ctx.mode ctx)) in
                        realize status
                          (check_synthesized ctx
                             (Term.Act
                                ( Kinetic,
                                  cx,
                                  fa,
                                  (sort_of_ty ctx (view_type ty "checking act"), canonical_head cx)
                                ))
                             sty ty tm.loc)))))
    (* Similarly, an application can always synthesize, but can also check, as a non-dependent application, if enough domains are ascribed or arguments are synthesizing. *)
    | Synth (App _), _ ->
        let fn, args = spine tm in
        let ctm, sty = synth_or_check_apps ctx fn args (Some ty) in
        (* We still have to check that the synthesized type is correct, as in check_of_synth. *)
        realize status (check_synthesized ctx ctm sty ty tm.loc)
    | Lam { name = { value = x; loc = xloc }; cube; implicit; dom; body }, _ -> (
        retry_if_stuck ty;
        match view_type ~severity ty "typechecking lambda" with
        | Canonical
            ( _,
              Pi
                (type dom modality n)
                ({ x = _; filter; implicit = piimplicit; doms; cods } :
                  (dom, modality, mode, n, _) pi_args),
              ins,
              tyargs ) -> (
            let modality = Modality.filter_modality filter in
            let Eq = eq_of_ins_zero ins in
            (* TODO: Move this into a helper function, it's too long to go in here. *)
            (* m is the outer (unfiltered) dimension of the pi-type; k is the filtered dimension at which the bound variables live. *)
            let m = BindCube.dim cods in
            let k = CubeOf.dim doms in
            (* If the domain was supplied, the lambda must be zero-dimensional, and the supplied domain must match the checking domain, including its modality, or at least contain it as a subtype (contravariance!).  Since the variable is bound at the checking domain anyway, if the supplied one is wrong we can go on to check the body. *)
            (match (dom, D.compare_zero m) with
            | Some _, Pos _ -> fatal (Unimplemented "domain-ascribed higher abstractions")
            | Some (dmod, dom), Zero ->
                Reporter.mortalize ~fallback:(fun () -> ()) @@ fun () ->
                (match Modality.compare_name dmod.value modality with
                | Ok () -> ()
                | Error (`Unequal (Wrap m)) ->
                    fatal ?loc:dmod.loc ~severity:Asai.Diagnostic.Error
                      (Modality_mismatch (`User, "checking ascribed lambda", m, modality))
                | Error ((`Not_found _ | `Wrong_tgt _) as e) ->
                    modality_fatal "checking ascribed lambda" (e :> modality_error));
                let (Locked (_, lctx)) = Ctx.lock ctx modality in
                let cdom = check Kinetic lctx dom (universe (Modality.src modality) D.zero) in
                let edom = eval_term (Ctx.env lctx) cdom in
                let got, expected = (PVal (lctx, edom), PVal (lctx, CubeOf.find_top doms)) in
                validate ?loc:dom.loc
                  (fun () -> subtype_of lctx (CubeOf.find_top doms) edom)
                  ~mismatch:(fun why ->
                    Unequal_synthesized_type { got; expected; which = None; why })
                  ~undetermined:(fun why -> Undetermined_synthesized_type { got; expected; why })
            | _ -> ());
            let Eq = D.plus_uniq (TubeOf.plus tyargs) (D.zero_plus m) in
            (* Extend the context by one variable for each type in doms, instantiated at the appropriate previous ones. *)
            let newargs, newnfs = dom_vars ctx modality doms in
            (* A helper function to update the status *)
            let mkstatus (xs : n variables) :
                (mode, b, s) status -> (mode, (b, (modality, n) dim_entry) snoc, s) status =
              function
              | Kinetic -> Kinetic
              | Potential (c, args, hyp) ->
                  let arg = CubeOf.mmap { map = (fun _ [ x ] -> Ctx.Binding.value x) } [ newnfs ] in
                  Potential
                    ( c,
                      Snoc (args, Arg (filter, piimplicit, arg, ins_zero m)),
                      fun tm -> hyp (Lam (xs, m, filter, piimplicit, tm)) ) in
            (* Apply and instantiate the codomain to those arguments to get a type to check the body at. *)
            let output = tyof_app cods tyargs filter newargs in
            (* A generated abstraction is a cube abstraction exactly when the function-type is higher-dimensional. *)
            let cube_kind =
              match (cube.value, D.compare_zero m) with
              | `Generated, Zero -> `Normal
              | `Generated, Pos _ -> `Cube (ref None)
              | ((`Normal | `Cube _) as c), _ -> c in
            match cube_kind with
            (* If the abstraction is not a cube, we slurp up the right number of lambdas for the dimension of the pi-type, requiring all but the top variable to be {implicit}, and the top variable to be implicit exactly when the pi-type is, and pick up the body inside them.  We do this by building a cube of variables of the right dimension while maintaining the current term as an indexed state.  We also build a sum of raw lengths, since we need that to extend the context.  Note that we never need to manually "count" how many faces there are in a cube of any dimension, or discuss how to put them in order: the counting and ordering is handled automatically by iterating through a cube. *)
            | `Normal -> (
                let module S = struct
                  type 'b t =
                    | Ok : (a, 'b, 'ab) N.plus * 'ab check located -> 'b t
                    | Missing of int
                end in
                let module Build = NICubeOf.Traverse (S) in
                match
                  Build.build_left k
                    {
                      build =
                        (fun fa -> function
                          | Ok
                              ( ab,
                                {
                                  value =
                                    Lam
                                      {
                                        name;
                                        cube = { value = `Normal | `Generated; _ };
                                        implicit;
                                        dom = _;
                                        body;
                                      };
                                  _;
                                } ) -> (
                              match (is_id_sface fa, implicit, piimplicit) with
                              | Some _, `Implicit, `Explicit ->
                                  fatal ?loc:name.loc
                                    (Unexpected_implicitness
                                       (`Implicit, "abstraction", "expecting explicit variable"))
                              | Some _, `Explicit, `Implicit ->
                                  fatal ?loc:name.loc
                                    (Unexpected_implicitness
                                       ( `Explicit,
                                         "abstraction",
                                         "the function-type is implicit, so its variable must be in braces"
                                       ))
                              | None, `Explicit, _ ->
                                  fatal ?loc:name.loc
                                    (Unexpected_implicitness
                                       (`Explicit, "abstraction", "expecting implicit variable"))
                              | _ ->
                                  Fwrap
                                    ( NFamOf
                                        (View.hinted name.value
                                           (Lazy.force
                                              (Ctx.Binding.value (CubeOf.find newnfs fa)).ty)),
                                      Ok (Suc ab, body) ))
                          | Ok (_, _) -> Fwrap (NFamOf (`Anon no_hints), Missing 1)
                          | Missing j -> Fwrap (NFamOf (`Anon no_hints), Missing (j + 1)));
                    }
                    (Ok (Zero, tm))
                with
                | Wrap (names, Ok (af, body)) ->
                    let xs = Variables (D.zero, D.zero_plus k, names) in
                    let ctx =
                      Ctx.vis ctx
                        (Modality.filter_idempotent filter)
                        D.zero (D.zero_plus k) names newnfs af in
                    Lam (xs, m, filter, piimplicit, check (mkstatus xs status) ctx body output)
                | Wrap (_, Missing j) -> fatal ?loc:cube.loc (Not_enough_lambdas j))
            | `Cube absdim -> (
                (match D.compare_zero m with
                | Zero -> mortal ?loc:cube.loc (Zero_dimensional_cube_abstraction "function")
                | Pos _ -> ());
                (* A cube abstraction binds the whole cube at once, so it is in braces exactly when the function-type is implicit. *)
                match (implicit, piimplicit) with
                | `Implicit, `Explicit ->
                    fatal ?loc:xloc
                      (Unexpected_implicitness
                         (`Implicit, "cube abstraction", "the function-type is explicit"))
                | `Explicit, `Implicit ->
                    fatal ?loc:xloc
                      (Unexpected_implicitness
                         ( `Explicit,
                           "cube abstraction",
                           "the function-type is implicit, so its variable must be in braces" ))
                | _ ->
                    (match !absdim with
                    | None -> absdim := Some (Wrap m, xloc)
                    | Some (Wrap m', xloc') -> (
                        match D.compare m m' with
                        | Eq -> ()
                        | Neq ->
                            let extra_remarks =
                              Option.to_list
                                (Option.map
                                   (fun loc -> Asai.Diagnostic.loctext ~loc "previous variable")
                                   xloc') in
                            (* The variables are bound at the dimension of the type anyway, so we can go on to check the body. *)
                            mortal ?loc:xloc ~extra_remarks
                              (Mismatched_dimensions_in_cube_abstraction (m', m))));
                    (* Here we don't need to slurp up lots of lambdas, but can make do with one. *)
                    let xs =
                      singleton_variables k
                        (View.hinted x (Lazy.force (Ctx.Binding.value (CubeOf.find_top newnfs)).ty))
                    in
                    let ctx = Ctx.cube_vis ctx (Modality.filter_idempotent filter) x newnfs in
                    Lam (xs, m, filter, piimplicit, check (mkstatus xs status) ctx body output)))
        | _ -> fatal (Checking_lambda_at_nonfunction (PVal (ctx, ty))))
    | Struct (Noeta, tms), Potential _ -> (
        retry_if_stuck ty;
        match view_type ~severity ty "typechecking comatch" with
        | Canonical (name, Codata ({ eta = Noeta; _ } as codata_args), ins, tyargs) ->
            let mn = is_id_ins ins <|> Comatching_at_degenerated_codata (phead name) in
            check_struct status Noeta ctx ty (cod_left_ins ins) mn codata_args tyargs tms
        | _ -> fatal (Comatching_at_noncodata (PVal (ctx, ty))))
    | Struct (Eta, tms), _ -> (
        retry_if_stuck ty;
        match view_type ~severity ty "typechecking tuple" with
        | Canonical (name, Codata ({ eta = Eta; _ } as codata_args), ins, tyargs) ->
            let mn = is_id_ins ins <|> Checking_tuple_at_degenerated_record (phead name) in
            check_struct status Eta ctx ty (cod_left_ins ins) mn codata_args tyargs tms
        | _ -> fatal (Checking_tuple_at_nonrecord (PVal (ctx, ty))))
    | Constr (constr, args), _ -> check_constr status ctx tm.loc constr args ty
    | Numeral n, _ ->
        if n.num < Z.zero then fatal (Anomaly "negative numeral");
        if n.den <= Z.zero then fatal (Anomaly "negative denominator");
        (* A numeral is built out of 'suc', 'zero', and 'quot' (if it's a decimal) constructors, plus if we're checking an integer at a type that has a 'one' constructor we use that instead of 'suc. zero.' so that for instance 1/2 becomes quot. (suc. zero.) (suc. one.) with an ordinary notation binding of / to quot. .  This is the reason we don't do the expansion into constructors at the postprocessing step, so we can use the type information to decide whether to use 'one.' or 'suc. zero.'.  *)
        let use_one =
          match view_type ~severity ty "checking numeral" with
          | Canonical (_, Data { constrs; _ }, _, _) -> Abwd.mem (Constr.intern "one") constrs
          | _ -> false in
        (* TODO: It would be better not to hardcode the constructor names.  It might also be nice to represent numerals more efficiently in syntax, as I think Agda does, rather than insisting on expanding them out completely into constructors. *)
        let zero = { value = Constr.intern "zero"; loc = tm.loc } in
        let one = { value = Constr.intern "one"; loc = tm.loc } in
        let suc = { value = Constr.intern "suc"; loc = tm.loc } in
        let quot = { value = Constr.intern "quot"; loc = tm.loc } in
        let expl (tm : _ check located) :
            _ Raw.constr_arg located * [ `Implicit | `Explicit ] located =
          (locate_opt tm.loc (`Arg tm.value), locate_opt tm.loc `Explicit) in
        let rec process_nat (n : Z.t) =
          if n = Z.zero then { value = Raw.Constr (zero, []); loc = tm.loc }
          else { value = Raw.Constr (suc, [ expl (process_nat (Z.sub n Z.one)) ]); loc = tm.loc }
        in
        let rec process_pos (n : Z.t) =
          if n = Z.one then { value = Raw.Constr (one, []); loc = tm.loc }
          else { value = Raw.Constr (suc, [ expl (process_pos (Z.sub n Z.one)) ]); loc = tm.loc }
        in
        let numeral =
          if n.den = Z.one then
            if use_one && n.num > Z.zero then process_pos n.num else process_nat n.num
          else
            {
              value = Raw.Constr (quot, [ expl (process_nat n.num); expl (process_pos n.den) ]);
              loc = tm.loc;
            } in
        check status ctx numeral ty
    | Synth (Match { tm; window; sort = `Implicit; branches; refutables; highers }), Potential _ ->
        check_implicit_match status ctx tm window branches refutables highers ty
    | Synth (Match { tm; window; sort = `Nondep i; branches; refutables = _; highers }), Potential _
      ->
        let (Wrap window) = get_window (Ctx.mode ctx) window in
        let (Locked (plus_lock, lctx)) = Ctx.lock ctx window in
        let stm, sty = synth Kinetic lctx tm in
        check_nondep_match status ctx stm sty window plus_lock branches i highers ty tm.loc
    (* We don't need to deal with `Explicit matches here, since they can always synthesize a type and hence be caught by the catch-all for checking synthesizing terms, below. *)
    (* Checking [] at a pi-type interprets it as a pattern-matching lambda over some empty datatype. *)
    | Empty_co_match, _ -> (
        match (view_type ~severity ty "checking empty (co)match", status) with
        | Canonical (_, Pi _, _, _), Potential _ -> check_empty_match_lam ctx ty `First
        | Canonical (_, Pi _, _, _), Kinetic -> kinetic_of_potential ctx tm ty "matching lambda"
        | _, _ -> check status ctx { value = Struct (Noeta, Abwd.empty); loc = tm.loc } ty)
    | Refute (tms, i), Potential _ -> check_refute ctx tms i
    (* Now we go through the canonical types. *)
    | Codata (fields, hints), Potential (head, apps, _) -> (
        match view_type ~severity ty "typechecking codata" with
        | Canonical (_, UU (_mode, dim), ins, tyargs) -> (
            match (D.compare_zero dim, Endpoints.hott (), !gel_ok) with
            | Pos _, Some _, false ->
                fatal (Unimplemented "general higher-dimensional types in HOTT: use glue")
            | _ ->
                let Eq = eq_of_ins_zero ins in
                check_codata status ctx `Opaque Noeta hints tyargs Emp
                  (Fibrancy.Codata.empty dim dim (Ctx.tctx ctx) Noeta
                     (readback_neu ctx (head_of_potential head) apps))
                  (Bwd.to_list fields))
        | _ -> fatal (Universe_expected (`Check, "codatatype", PVal (ctx, ty))))
    | SelfRecord (fields, opacity, hints), Potential (head, apps, _) -> (
        match view_type ~severity ty "typechecking self-record" with
        | Canonical (_, UU (_mode, dim), ins, tyargs) -> (
            match (D.compare_zero dim, Endpoints.hott (), !gel_ok) with
            | Pos _, Some _, false ->
                fatal (Unimplemented "general higher-dimensional types in HOTT: use glue")
            | _ -> (
                let Eq = eq_of_ins_zero ins in
                let has_higher_fields =
                  Bwd.fold_left
                    (fun acc (Field.Wrap fld, _) ->
                      match acc with
                      | Some () -> Some ()
                      | None -> (
                          match D.compare (Field.dim fld) D.zero with
                          | Eq -> None
                          | Neq -> Some ()))
                    None fields in
                match has_higher_fields with
                | Some () -> fatal (Unimplemented "higher fields in record types: use codata")
                | None ->
                    check_codata status ctx opacity Eta hints tyargs Emp
                      (Fibrancy.Codata.empty dim dim (Ctx.tctx ctx) Eta
                         (readback_neu ctx (head_of_potential head) apps))
                      (Bwd.to_list fields)))
        | _ -> fatal (Universe_expected (`Check, "codatatype", PVal (ctx, ty))))
    | Record (xs, fields, opacity, hints), Potential (head, apps, _) -> (
        match view_type ~severity ty "typechecking record" with
        | Canonical (_, UU (_mode, dim), ins, tyargs) -> (
            match (D.compare_zero dim, Endpoints.hott (), !gel_ok) with
            | Pos _, Some _, false ->
                fatal (Unimplemented "general higher-dimensional types in HOTT: use glue")
            | _ ->
                let Eq = eq_of_ins_zero ins in
                let (Vars (af, vars)) =
                  vars_of_names (fun j -> Wrong_boundary_of_record j) xs.loc dim xs.value in
                check_record status dim ctx opacity hints tyargs vars Emp Zero af Emp
                  (Fibrancy.Codata.empty dim dim (Ctx.tctx ctx) Eta
                     (readback_neu ctx (head_of_potential head) apps))
                  None fields)
        | _ -> fatal (Universe_expected (`Check, "record type", PVal (ctx, ty))))
    | Data (constrs, hints), Potential (head, apps, _) ->
        (* For a datatype, the type to check against might not be a universe, it could include indices. *)
        let n = typefam ctx ty in
        let (Wrap num_indices) = Fwn.of_int n in
        (* Read back the datatype's type family: the head applied to the parameters it has been given so far, e.g. "Vec A".  This is stored in the checked term so that at evaluation time the value-level tyfam can be filled in directly. *)
        let tyfam = readback_neu ctx (head_of_potential head) apps in
        check_data ~recursive:`Nonrecursive ~hints ~tyfam status ctx ty num_indices Abwd.empty
          (Bwd.to_list constrs)
    (* If we have a term that's not valid outside a case tree, we bind it to a global metavariable. *)
    | Struct (Noeta, _), Kinetic -> kinetic_of_potential ctx tm ty "comatch"
    | Synth (Match _), Kinetic -> kinetic_of_potential ctx tm ty "match"
    | Refute _, Kinetic -> kinetic_of_potential ctx tm ty "match"
    | Codata _, Kinetic -> kinetic_of_potential ctx tm ty "codata"
    | SelfRecord _, Kinetic -> kinetic_of_potential ctx tm ty "sig"
    | Record _, Kinetic -> kinetic_of_potential ctx tm ty "sig"
    | Data _, Kinetic -> kinetic_of_potential ctx tm ty "data"
    (* If the user left a hole, we create an eternal metavariable. *)
    (* A placeholder creates a unification metavariable.  In a case tree, it is a leaf. *)
    | Unif err, _ -> (
        match status with
        | Kinetic -> make_unif ctx ty tm.loc err
        | Potential _ -> Realize (make_unif ctx ty tm.loc err))
    | Hole { scope = vars; loc = pos; li; ri; num }, _ ->
        (* Holes aren't numbered by the file they appear in. *)
        let meta =
          Meta.make_hole (Ctx.mode ctx) (Ctx.raw_length ctx) (Ctx.tctx ctx) (energy status) in
        num := Meta.hole_number meta;
        (* Like the context of any metavariable, a hole's context and type are read back for internal use rather than display, since they are also used to check its eventual solution.  The printer for holes re-evaluates them and reads them back again for display. *)
        let ty = readback_val ctx ty in
        let termctx = readback_ctx ctx in
        Global.add_hole meta pos ~vars ~termctx ~ty ~status ~li ~ri;
        (* The hole might be solved later with a term containing occurrences of currently-being-defined constants, so we record it as blocking any enclosing occurrence-analysis scope. *)
        Positivity.record_hole meta;
        Meta (meta, Global_meta, energy status)
    (* If we have a synthesizing term, we synthesize it. *)
    | Synth stm, _ -> check_of_synth status ctx stm tm.loc ty
    (* We pass through case tree leaf markers *)
    | Realize ktm, Potential _ -> Realize (check Kinetic ctx (locate_opt tm.loc ktm) ty)
    | Realize ktm, Kinetic -> check Kinetic ctx (locate_opt tm.loc ktm) ty
    (* Nothing is embedded *)
    | Embed _, _ -> .
    | First alts, _ ->
        (* The errors from alternatives that failed are reported only if they all fail. *)
        let rec go errs = function
          | [] ->
              if Bwd.is_empty errs then fatal (Choice_mismatch (PVal (ctx, ty)))
              else Reporter.replay errs
          | (test, alt, passthru) :: alts -> (
              match (view_type ty "check_first", test) with
              | Canonical (_, Data { constrs = data_constrs; _ }, _, _), `Data constrs ->
                  if
                    List.for_all
                      (fun constr ->
                        Bwd.exists (fun (data_constr, _) -> constr = data_constr) data_constrs)
                      constrs
                  then try_alt errs alt passthru alts
                  else go errs alts
              | Canonical (_, Codata { fields = codata_fields; _ }, _, _), `Codata fields ->
                  if
                    List.for_all
                      (fun field ->
                        Bwd.exists
                          (fun (CodatafieldAbwd.Entry (codata_field, _)) ->
                            field = Field.to_string codata_field)
                          codata_fields)
                      fields
                  then try_alt errs alt passthru alts
                  else go errs alts
              | _, `Any -> try_alt errs alt passthru alts
              | _ -> go errs alts)
        and try_alt errs alt passthru alts =
          let check_alt () = check status ctx (locate_opt tm.loc alt) ty in
          if passthru then
            (* A failed alternative is backtracked, since we go on to try others. *)
            match Control.capture check_alt with
            | Ok result -> result
            | Error alt_errs -> go (Bwd.append errs (Bwd.to_list alt_errs)) alts
          else check_alt () in
        go Emp alts
    | Oracle tm, _ -> (
        let ctm = check Kinetic ctx tm ty in
        let etm = eval_term (Ctx.env ctx) ctm in
        match Oracle.ask (Ask (ctx, etm)) with
        | Ok () -> (
            (* TODO: try just "realize ctm" *)
            match status with
            | Kinetic -> ctm
            | Potential _ -> Realize ctm)
        | Error err -> fatal err)
    | Weaken (body, Eq), _ -> (
        match Ctx.pop ctx with
        | Ok (Pop (ctx, Eq, Eq, n, f)) ->
            weaken_dim n f (check (pop_status n f status) ctx (locate_opt tm.loc body) ty)
        | Error e -> fatal (Anomaly ("failed to weaken raw term: " ^ e))) in
  with_loc tm.loc @@ fun () ->
  Annotate.ctx status ctx tm;
  Annotate.ty ctx ty;
  let result = go () in
  Annotate.tm ctx result;
  result

(* Postpone a typechecking problem that can't be solved yet because some value, such as the type of the term, is stuck on unsolved unification metavariables.  We return a delayed metavariable of the given type in place of the term it would produce, and retry the problem once that value is no longer stuck.  This typically happens at the end of the command, outside the dynamic extent in which the problem arose.  So we restore the owner of new metavariables and the set of constants being defined, but we can't record occurrences in the occurrence-analysis scope that is active now, so we conservatively record the problem as recursive. *)
and postpone_problem : type mode smode a b.
    (mode, a, b) Ctx.t ->
    stuck:(smode, kinetic) value ->
    (mode, kinetic) value ->
    Asai.Range.t option ->
    run:(unit -> (mode, b, kinetic) term) ->
    report:(unit -> unit) ->
    (mode, b, kinetic) term =
 fun ctx ~stuck ty loc ~run ~report ->
  let meta, delayed = new_unif ~delayed:true ctx ty loc None in
  Positivity.record `Recursive;
  let owner = Meta.current_owner () in
  let beingdefined = Positivity.beingdefined () in
  let attempt () =
    let vstuck = view_term stuck in
    match blocker_of vstuck with
    | Some _ -> `Stuck (Equal.blockers_of vstuck)
    | None ->
        let ctm =
          with_loc loc @@ fun () ->
          Meta.with_owner_opt owner @@ fun () ->
          Positivity.run @@ fun () ->
          Positivity.run_beingdefined beingdefined @@ fun () ->
          Reporter.try_with
            ~fatal:(fun d ->
              Global.release_unif meta (Failed Kinetic);
              fatal_diagnostic d)
            run in
        Global.release_unif meta ctm;
        `Done in
  Global.postpone ~blockers:(Equal.blockers_of (view_term stuck)) ~attempt ~report;
  delayed

(* Postpone checking a term whose type is stuck, such as an abstraction that has to know whether the type is a function-type. *)
and postpone_check : type mode a b.
    (mode, a, b) Ctx.t -> a check located -> (mode, kinetic) value -> (mode, b, kinetic) term =
 fun ctx tm ty ->
  postpone_problem ctx ~stuck:ty ty tm.loc
    ~run:(fun () -> check Kinetic ctx tm ty)
    ~report:(fun () -> mortal ?loc:tm.loc (Undetermined_checking_type (PVal (ctx, ty))))

(* Postpone applying a function whose type is stuck, so that we don't know whether it is a function-type or a universe.  We don't know the type of the result either, so we make a new metavariable for it, which can be solved by later comparisons, and compare it to the actual type of the result once we know it. *)
and postpone_apps : type mode a b.
    (mode, a, b) Ctx.t ->
    (mode, b, kinetic) term located ->
    (mode, kinetic) value ->
    a check located ->
    (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list ->
    (mode, b, kinetic) term * (mode, kinetic) value =
 fun ctx sfn sty fn args ->
  let loc =
    match List.rev args with
    | (loc, _, _) :: _ -> loc
    | [] -> sfn.loc in
  (* If the problem is never solved, it is reported, so we don't also report the metavariable for its type. *)
  let rty =
    make_unif ctx
      (universe (Ctx.mode ctx) D.zero)
      loc (Some (Dependent "type of postponed application")) in
  let erty = eval_term (Ctx.env ctx) rty in
  let tm =
    postpone_problem ctx ~stuck:sty erty loc
      ~run:(fun () ->
        let tm, ty = synth_apps ctx sfn sty fn args in
        check_synthesized ctx tm ty erty loc)
      ~report:(fun () ->
        mortal ?loc:sfn.loc (Undetermined_function_type (PTerm (ctx, sfn.value), PVal (ctx, sty))))
  in
  (tm, erty)

(* Check an application of a constructor, against a datatype having that constructor or (by eta-expansion) against a function-type. *)
and check_constr : type mode a b s.
    (mode, b, s) status ->
    (mode, a, b) Ctx.t ->
    (* The location of the entire constructor application, used for eta-expansion. *)
    Asai.Range.t option ->
    Constr.t located ->
    (a check Raw.constr_arg located * [ `Implicit | `Explicit ] located) list ->
    (mode, kinetic) value ->
    (mode, b, s) term =
 fun status ctx loc ({ value = constr; loc = constr_loc } as lconstr) args ty ->
  match view_type ~severity:Asai.Diagnostic.Error ty "typechecking constr" with
  | Canonical
      (type hmode mn m n)
      ((name, Data { dim; indices = Filled _ty_indices; constrs; _ }, ins, tyargs) :
        (hmode, kinetic) head * _ * (mn, m, n) insertion * (D.zero, mn, mn, mode normal) TubeOf.t)
    -> (
      let Eq = eq_of_ins_zero ins in
      (* We don't need the *types* of the parameters or indices, which are stored in the type of the constant name.  The variable ty_indices (defined above) contains the *values* of the indices of this instance of the datatype, while tyargs (defined by view_type, above) contains the instantiation arguments of this instance of the datatype.  We check that the dimensions agree, and find our current constructor in the datatype definition. *)
      match Abwd.find_opt constr constrs with
      | None -> fatal ?loc:constr_loc (No_such_constructor (`Data (phead name), constr))
      | Some (Dataconstr { env; ty = constr_ty; fnty = _ }) ->
          (* We recover the constructor's arity from the pi-depth of its stored function-type, to drive the conversion of the instantiation arguments below. *)
          let (Wrap lgth) = pi_arity constr_ty in
          (* If the boundary contains unification metavariables, they must be instances of this constructor too. *)
          let implicits = pi_implicits constr_ty in
          let explicit_arity = List.length (List.filter (fun i -> i = `Explicit) implicits) in
          TubeOf.miter
            { it = (fun _ [ arg ] -> Unify.refine_to_constr ctx arg.tm constr explicit_arity) }
            [ tyargs ];
          (* To typecheck a higher-dimensional instance of our constructor constr at the datatype, all the instantiation arguments must also be applications of lower-dimensional versions of that same constructor.  We check this, and extract the arguments of those lower-dimensional constructors.  What we naturally have is a *tube of lists*, but what check_at_pi wants is a *vector of tubes*, one per constructor argument; we do the conversion with a multiple-output traversal, as in readback and equality. *)
          let tyarg_args =
            find_tyarg_args ~check_dim:"checking constr" constr lgth tyargs
              ~wrong_arity:(fun () -> Anomaly "inst arg wrong num args in checking constr")
              ~wrong_constr:(fun tmname ->
                Missing_instantiation_constructor (constr, `Constr tmname))
              ~not_constr:(fun tm ->
                Missing_instantiation_constructor (constr, `Nonconstr (PNormal (ctx, tm)))) in
          (* Now we walk the evaluation of the constructor's function-type, checking each user-supplied argument against the current domain (instantiated at the corresponding arguments of the lower-dimensional constructors, from tyarg_args) and applying the codomain to the checked argument to continue.  The final codomain is then the constructor's output type (the datatype applied to the parameters and indices) evaluated at all the checked arguments. *)
          let out, newargs =
            check_at_pi lconstr ctx (dim_env env) (eval_term env constr_ty) implicits args
              tyarg_args in
          (* The last thing to do is check that this output type is the type we are checking against.  Since the constructor's function-type came from that very type, the parameters agree automatically, so this amounts to comparing the indices; thus a constructor application "checks against the parameters but synthesizes the indices" in some sense.  The output is uninstantiated, a "vertex" of the higher-dimensional type, so we instantiate it at the same arguments before comparing; this means those arguments will be unnecessarily compared against themselves, but they should always be physically (==) equal, so equality-checking will short-circuit and return instantly. *)
          let outty = inst out tyargs in
          realize status
            (check_synthesized ~compare:equal_val ctx
               (Term.Constr (constr, dim, newargs))
               outty ty loc))
  (* A constructor can also check at a function-type by eta-expansion. *)
  | Canonical (_, Pi { x; implicit; _ }, _, _) ->
      let name = locate_opt None (option_of_binder_name (top_variable x)) in
      let cube, fa =
        match D.compare_zero (dim_variables x) with
        | Zero -> (locate_opt None `Normal, None)
        | Pos _ ->
            (locate_opt None (`Cube (ref None)), Some (Any_sface (id_sface (dim_variables x))))
      in
      let weaken (arg : a Raw.check Raw.constr_arg located) :
          a N.suc Raw.check Raw.constr_arg located =
        match arg.value with
        | `Arg t -> locate_opt arg.loc (`Arg (Weaken (t, Eq)))
        | `Face (label, t) -> locate_opt arg.loc (`Face (label, Weaken (t, Eq)))
        | `Dot -> locate_opt arg.loc `Dot in
      (* The eta-expanded abstraction has the implicitness of the function-type, and so does the argument it supplies to the constructor. *)
      let args =
        List.fold_right
          (fun (arg, i) acc -> (weaken arg, i) :: acc)
          args
          [ (locate_opt None (`Arg (Synth (Var (Top, fa)))), locate_opt None implicit) ] in
      let body = locate_opt loc (Constr ({ value = constr; loc = constr_loc }, args)) in
      check status ctx (locate_opt loc (Lam { name; cube; implicit; dom = None; body })) ty
  | _ -> fatal (No_such_constructor (`Other (PVal (ctx, ty)), constr))

(* Check the type ascribed to a term speculatively, so that if it fails the caller can try something else.  If it fails only due to dependent errors, though, we fail right away, since the ascription might actually be correct once those errors are fixed. *)
and check_ascription : type mode a b.
    (mode, a, b) Ctx.t ->
    a check located ->
    ((mode, b, kinetic) term, Reporter.pending Bwd.t) Result.t =
 fun ctx aty ->
  match Control.speculate (fun () -> check Kinetic ctx aty (universe (Ctx.mode ctx) D.zero)) with
  | Ok (cty, ps) ->
      Reporter.release ps;
      Ok cty
  | Error ps when Bwd.for_all is_dependent (Reporter.pending_errors ps) -> Reporter.replay ps
  | Error ps -> Error ps

(* Deal with a synthesizing term in checking position. *)
and check_of_synth : type mode a b s.
    ?nosynth:Code.t Asai.Diagnostic.t ->
    (mode, b, s) status ->
    (mode, a, b) Ctx.t ->
    a synth ->
    Asai.Range.t option ->
    (mode, kinetic) value ->
    (mode, b, s) term =
 fun ?nosynth status ctx stm loc ty ->
  match stm with
  | Asc (ctm, aty) -> (
      (* If the term is synthesizing because it is ascribed, then we can accumulate errors.  This will rarely happen in normal use, since there is no need to ascribe a term that's in checking position, but it can occur with some alternative frontends.  First, we check the ascription speculatively.  If it fails only due to dependent errors, then it might actually be correct once those errors are fixed, so we don't go on to do anything else. *)
      match check_ascription ctx aty with
      | Error asc_errs -> (
          (* If the ascription fails to check, we can proceed to check the ascribed term against the supplied type instead.  If that succeeds, we report the errors in the ascription but can go on to other parts of the program using the term so checked. *)
          match Control.speculate (fun () -> check status ctx ctm ty) with
          | Ok (tm, ps) ->
              Reporter.release asc_errs;
              Reporter.release ps;
              tm
          | Error ps ->
              Reporter.release asc_errs;
              Reporter.replay ps)
      | Ok cty -> (
          let ety = eval_term (Ctx.env ctx) cty in
          (* It suffices for the synthesized type to be a subtype of the checking type. *)
          match retrying (fun () -> subtype_of ctx ety ty) with
          | Ok () -> check status ctx ctm ety
          (* If we can't tell yet whether the ascription agrees with the checking type, we check the term against the ascription and guard it by the comparison. *)
          | Error (Stuck (why, _)) -> (
              let tm = check status ctx ctm ety in
              match kinetic_of status tm with
              | Some ktm -> realize status (check_synthesized ctx ktm ety ty loc)
              | None ->
                  fatal
                    (Unequal_synthesized_type
                       { got = PVal (ctx, ety); expected = PVal (ctx, ty); which = None; why }))
          | Error (Unequal why) -> (
              let mismatch =
                Code.Unequal_synthesized_type
                  { got = PVal (ctx, ety); expected = PVal (ctx, ty); which = None; why } in
              (* If the ascription is a valid type that disagrees with the checking type, we don't know which of them is wrong.  Thus, we check the term against both. *)
              (* We only use the diagnostics from checking against the ascription, not the resulting term, so we always backtrack its effects on the state. *)
              let asc_result = Control.trial (fun () -> check status ctx ctm ety) in
              let result = Control.speculate (fun () -> check status ctx ctm ty) in
              match (asc_result, result) with
              | Ok (_, asc_ps), Ok (tm, _) ->
                  (* If both succeed, then we report the mismatch, but can go on with the rest of the term.  We report any other diagnostics relative to the ascription, since that's the check the user will really expect to happen. *)
                  mortal mismatch;
                  Reporter.release asc_ps;
                  tm
              | Error asc_errs, Ok (tm, _) ->
                  (* If it fails to check against the ascription but checks against the outer type, we report those errors since the user was wrong that that term has the type they ascribed to it, but we can go on with the rest of the term using the outer-checked term. *)
                  mortal mismatch;
                  Reporter.release asc_errs;
                  tm
              | Ok (_, asc_ps), Error _ ->
                  (* If it checks against the ascription but not the outer type, the only error is the type mismatch, but we can't go on without a well-typed term. *)
                  mortal mismatch;
                  Reporter.release asc_ps;
                  fatal (Fatalize "ascription mismatch")
              | Error asc_errs, Error _ ->
                  (* Finally, if it fails to check against both, we can't go on, but we only report the errors from the check against the ascription, since that's the only check the user will really expect to happen. *)
                  mortal mismatch;
                  Reporter.replay asc_errs)))
  | _ -> (
      let sval, sty = synth ?nosynth status ctx { value = stm; loc } in
      (* It suffices for the synthesized type to be a subtype of the checking type. *)
      match kinetic_of status sval with
      | Some ktm -> realize status (check_synthesized ctx ktm sty ty loc)
      | None -> (
          match retrying (fun () -> subtype_of ctx sty ty) with
          | Ok () -> sval
          | Error (Unequal why | Stuck (why, _)) ->
              fatal
                (Unequal_synthesized_type
                   { got = PVal (ctx, sty); expected = PVal (ctx, ty); which = None; why })))

(* Check that the type synthesized by a term is a subtype of (or with [compare], equal to) the type it is being checked against, returning the term if so.  If this comparison is stuck on unsolved metavariables, the term can't be used yet, since it might be ill-typed.  So we return instead a "guarded" delayed metavariable at the checking type, and postpone the comparison, releasing the metavariable as the term once the types are known to agree. *)
and check_synthesized : type mode a b.
    ?compare:((mode, a, b) Ctx.t -> (mode, kinetic) value -> (mode, kinetic) value -> unit Err.t) ->
    ?mismatch:(Unequal.t -> Code.t) ->
    ?undetermined:(Unequal.t -> Code.t) ->
    (mode, a, b) Ctx.t ->
    (mode, b, kinetic) term ->
    (mode, kinetic) value ->
    (mode, kinetic) value ->
    Asai.Range.t option ->
    (mode, b, kinetic) term =
 fun ?(compare = subtype_of) ?mismatch ?undetermined ctx ktm sty ty loc ->
  (* The errors to report if the types turn out to be unequal, or are never determined to be equal. *)
  let mismatch =
    Option.value mismatch ~default:(fun why ->
        Code.Unequal_synthesized_type
          { got = PVal (ctx, sty); expected = PVal (ctx, ty); which = None; why }) in
  let undetermined =
    Option.value undetermined ~default:(fun why ->
        Code.Undetermined_synthesized_type { got = PVal (ctx, sty); expected = PVal (ctx, ty); why })
  in
  (* Implicit arguments aren't inserted at the end of an application spine, so if a term of implicit function-type is checked against a type that isn't a function-type, the user probably forgot to apply it to "." or "…". *)
  let extra_remarks () =
    Reporter.discard_errors ~fallback:(fun () -> []) @@ fun () ->
    match (view_type sty "check_synthesized", view_type ty "check_synthesized") with
    | Canonical (_, Pi { implicit = `Implicit; _ }, _, _), Canonical (_, Pi _, _, _) -> []
    | Canonical (_, Pi { implicit = `Implicit; _ }, _, _), _ ->
        [
          Asai.Diagnostic.loctext
            "the term has an implicit function-type: to insert its implicit arguments, apply it to \".\" or \"…\"";
        ]
    | _ -> [] in
  match retrying (fun () -> compare ctx sty ty) with
  | Ok () -> ktm
  | Error (Stuck (why, blockers)) ->
      let meta, guarded = new_unif ~delayed:true ctx ty loc None in
      let last = ref why in
      let attempt () =
        match compare ctx sty ty with
        | Ok () ->
            Global.release_unif meta ktm;
            `Done
        | Error (Stuck (why, blockers)) ->
            last := why;
            `Stuck blockers
        | Error (Unequal why) ->
            Global.release_unif meta (Failed Kinetic);
            mortal ?loc ~extra_remarks:(extra_remarks ()) (mismatch why);
            `Done in
      let report () = mortal ?loc (undetermined !last) in
      Global.postpone ~blockers ~attempt ~report;
      guarded
  | Error (Unequal why) -> fatal ~extra_remarks:(extra_remarks ()) (mismatch why)

(* Deal with checking a potential term in kinetic position *)
and kinetic_of_potential : type mode a b.
    (mode, a, b) Ctx.t ->
    a check located ->
    (mode, kinetic) value ->
    string ->
    (mode, b, kinetic) term =
 fun ctx tm ty sort ->
  emit (Bare_case_tree_construct sort);
  (* We create a metavariable to store the potential value. *)
  let meta =
    Meta.make_def (`Bare sort) (Ctx.mode ctx) (Ctx.raw_length ctx) (Ctx.tctx ctx) Potential in
  (* We first define the metavariable without a value, as an "axiom", just as we do for global constants.  This isn't necessary for recursion, since this metavariable can't refer to itself, but so that with_meta_definition will be able to find it for consistency. *)
  let termctx = readback_ctx ctx in
  let vty = readback_val ctx ty in
  Global.add_meta meta ~termctx ~tm:`Axiom ~ty:vty ~energy:Potential;
  (* Then we check the value and redefine the metavariable to be that value. *)
  let tmstatus = Potential (Meta (meta, Ctx.env ctx), Emp, fun x -> x) in
  let cv = check tmstatus ctx tm ty in
  Global.set_meta meta cv;
  (* Finally, we return the metavariable. *)
  Term.Meta (meta, Global_meta, Kinetic)

and synth_or_check_let : type mode a b s p.
    ?nosynth:Code.t Asai.Diagnostic.t ->
    ?synthed:((mode, kinetic) value -> unit) ->
    (mode, b, s) status ->
    (mode, a, b) Ctx.t ->
    string option ->
    string located list located ->
    a synth located ->
    a N.suc check located ->
    ((mode, kinetic) value, p) Perhaps.t ->
    (mode, b, s) term * ((mode, kinetic) value, p) Perhaps.not =
 fun ?nosynth ?synthed status ctx name premod v body ty ->
  (* A non-recursive let-binding can be modal, but the modality must be tangible. *)
  match Modality.of_name_tgt (Ctx.mode ctx) premod.value with
  | Error e -> modality_fatal "checking let-in" (e :> modality_error)
  | Ok (Wrap (type dom modality) (modality : (dom, modality, mode) Modality.t)) -> (
      if not (Modality.tangible modality) then fatal (Intangible_modality modality);
      let (Locked (plus, lctx)) = Ctx.lock ctx modality in
      (* The bound value is checked in an occurrence-analysis scope, and the resulting verdict is stored as the "dirt" of the new variable's binding, so that references to the variable from datatype constructor types can detect occurrences of currently-being-defined constants hiding in its value.  If the bound value (or its ascribed type) fails to typecheck, we record it as Failed and go on to check the body. *)
      let checked, dirt =
        Positivity.scope @@ fun () ->
        Reporter.mortalize ~fallback:(fun () -> None) @@ fun () ->
        Option.some
        @@
        (* If the bound term contains no case-tree constructs, we check it as an ordinary kinetic term. *)
        if not (synth_has_case_tree v.value) then
          let sv, svty = synth Kinetic lctx v in
          let ev = eval_at (Ctx.env lctx) sv svty in
          (sv, { tm = ev; ty = Lazy.from_val svty })
        else
          (* Otherwise, we can allow the bound term to be a case tree, i.e. a potential term.  But in a checked "let" expression, the term being bound is a kinetic one, and must be so that its value can be put into the environment when the term is evaluated.  We deal with this by binding a *metavariable* to the bound term and then taking the value of that metavariable as the kinetic term to actually be bound.  *)
          (* First we make the metavariable. *)
          let local = Meta.local_name name in
          let meta =
            Meta.make_def `Let (Ctx.mode lctx) (Ctx.raw_length lctx) (Ctx.tctx lctx) Potential in
          let termctx = readback_ctx lctx in
          (* A new status in which to check the value of that metavariable; now it is the "current constant" being defined. *)
          let tmstatus = Potential (Meta (meta, Ctx.env lctx), Emp, fun x -> x) in
          let sv, svty =
            match v.value with
            | Asc (vtm, rvty) ->
                (* If the bound term is explicitly ascribed, then we can give the metavariable a type while checking its body.  This is probably mainly only useful with "let rec". *)
                let vty = check Kinetic lctx rvty (universe (Ctx.mode lctx) D.zero) in
                Global.add_meta ?local meta ~termctx ~tm:`Axiom ~ty:vty ~energy:Potential;
                let evty = eval_term (Ctx.env lctx) vty in
                let cv = check tmstatus lctx vtm evty in
                Global.set_meta meta cv;
                (cv, evty)
            | _ ->
                (* Otherwise, we just synthesize the term.  But first we bind the meta to a specific error value, so that if it is referred to before we have installed its type below, the user gets a meaningful bug report. *)
                Global.add_meta_error meta (Typeless_meta (meta, `Let));
                (* We pass in a ?synthed callback so that if the type is deduced before the entire term is typechecked, we go ahead and install it immediately into the metavariable, in case some other part of typechecking the term depends on it. *)
                let synthed svty =
                  let vty = readback_val lctx svty in
                  Global.add_meta ?local meta ~termctx ~tm:`Axiom ~ty:vty ~energy:Potential in
                let sv, svty = synth ~synthed tmstatus lctx v in
                (* Now the type is already installed and we can just set the value. *)
                Global.set_meta meta sv;
                (sv, svty) in
          (* We turn that metavariable into a value. *)
          let head =
            Live
              (Value.Meta { meta; kind = Global_meta; env = Ctx.env lctx; ins = zero_ins D.zero })
          in
          let tm =
            (* Glued evaluation: we delay evaluating the term until it's needed. *)
            Neu
              {
                head;
                args = Emp;
                value = lazy_eval (Ctx.env lctx) sv;
                ty = Lazy.from_val svty;
                acted = [];
              } in
          (Term.Meta (meta, Global_meta, Kinetic), { tm; ty = Lazy.from_val svty }) in
      (* Either way, we end up with a checked term 'v' and a normal form 'nf'.  We use the latter to extend the context.  If it failed, we instead bind the variable to a failed value, so that parts of the body that need to inspect it fail silently, while the others can still be checked. *)
      let v, newctx =
        match checked with
        | Some (v, nf) -> (v, Ctx.ext_let ~dirt ctx modality name nf)
        | None -> (Term.Failed Kinetic, Ctx.ext_failed_let ctx modality name) in
      (* Now we update the status of the original constant being checked *)
      let status : (mode, (b, (modality, D.zero) dim_entry) snoc, s) status =
        match status with
        | Potential (c, args, hyp) ->
            Potential (c, args, fun body -> hyp (Let (name, Modal (modality, plus, v), body)))
        | Kinetic -> Kinetic in
      (* And synthesize or check the body in the extended context. *)
      Annotate.ctx status newctx body;
      match (ty, body) with
      | Some ty, _ ->
          let sbody = check status newctx body ty in
          (Term.Let (name, Modal (modality, plus, v), sbody), Not_some)
      | None, { value = Synth body; loc } ->
          (* The type of the body is the type of the entire let-binding, so we pass in the ?synthed callback. *)
          let sbody, sbodyty = synth ?synthed status newctx { value = body; loc } in
          (Term.Let (name, Modal (modality, plus, v), sbody), Not_none sbodyty)
      | None, _ -> fatal_or nosynth (Nonsynthesizing "let-expression without synthesizing body"))

and synth_or_check_letrec : type mode a b c ac s p.
    ?nosynth:Code.t Asai.Diagnostic.t ->
    ?synthed:((mode, kinetic) value -> unit) ->
    (mode, b, s) status ->
    (mode, a, b) Ctx.t ->
    (a, c, ac) Raw.tel ->
    (ac check located, c) Vec.t ->
    ac check located ->
    ((mode, kinetic) value, p) Perhaps.t ->
    (mode, b, s) term * ((mode, kinetic) value, p) Perhaps.not =
 fun ?nosynth ?synthed status ctx rvtys vtms body ty ->
  (* First we create the metavariables, checking their types, which are a telescope since each can depend on the previous ones.  If one of them fails, we record it as Failed and go on to check the others; then its variable will have a failed type. *)
  let metas = make_letrec_metas (Meta.new_letrec_block ()) ctx rvtys vtms in
  (* Now we check the bound terms. *)
  let ac = Raw.bplus_of_tel rvtys in
  check_letrec_bindings ctx ac metas vtms;
  (* The body is checked in a context where the variables are let-bound to their metavariables, as with a sequence of ordinary let-bindings. *)
  let (Letrec_body_ctx (newctx, wrap) : (mode, ac, b, s) letrec_body_ctx) =
    letrec_body_ctx (Ctx.env ctx) ctx ac (plus_with_no_locks (Ctx.mode ctx)) metas in
  (* Now we update the status of the original constant being checked *)
  let status : (mode, _, s) status =
    match status with
    | Potential (c, args, hyp) -> Potential (c, args, fun x -> hyp (wrap x))
    | Kinetic -> Kinetic in
  (* And synthesize or check the body in the extended context. *)
  Annotate.ctx status newctx body;
  match (ty, body) with
  | Some ty, _ ->
      let sbody = check status newctx body ty in
      (wrap sbody, Not_some)
  | None, { value = Synth body; loc } ->
      (* The type of the body is the type of the entire let-binding, so we pass in the ?synthed callback. *)
      let sbody, sbodyty = synth ?synthed status newctx { value = body; loc } in
      (wrap sbody, Not_none sbodyty)
  | None, _ -> fatal_or nosynth (Nonsynthesizing "let-expression without synthesizing body")

(* Create a global metavariable for each variable of a let-rec, checking its type and giving it that type in Global.  All the metavariables live in the context of the let-rec, and each type is checked in that context extended by aliases for the previous variables, which refer directly to their metavariables.  We save that context as the context of the metavariable. *)
and make_letrec_metas : type mode a b c ac v.
    Meta.letrec_block ->
    (mode, a, b) Ctx.t ->
    (a, c, ac) Raw.tel ->
    (v located, c) Vec.t ->
    ((mode, b) letrec_meta, c) Vec.t =
 fun block ctx tel vtms ->
  let mode = Ctx.mode ctx in
  match (tel, vtms) with
  | Emp, [] -> []
  | Ext (x, _, modality, rty, tel), _ :: vtms -> (
      (* A let-rec is NOT allowed to be modal.  I had technical problems with context manipulation in trying to figure out how to check a modal letrec, plus I'm not even sure what that would mean semantically. *)
      match Modality.of_name_tgt mode modality.value with
      | Error e -> modality_fatal "checking let-rec" (e :> modality_error)
      | Ok (Wrap modality) -> (
          match Modality.compare_id modality with
          | Neq -> fatal (Unimplemented "modal let-rec variables")
          | Eq ->
              (* The type is recorded as Failed if it fails to typecheck, or if it typechecks with a failed part that evaluating it needs to inspect right away. *)
              let cty, ety =
                Reporter.mortalize ~fallback:(fun () -> (Term.Failed Kinetic, failed_type mode))
                @@ fun () ->
                let cty = check Kinetic ctx rty (universe mode D.zero) in
                (cty, eval_term (Ctx.env ctx) cty) in
              (* We create the metavariable and define it temporarily as an axiom with this type. *)
              let local = Meta.local_name x in
              let meta =
                Meta.make_def (`Letrec block) mode (Ctx.raw_length ctx) (Ctx.tctx ctx) Potential
              in
              Global.add_meta ?local meta ~termctx:(readback_ctx ctx) ~tm:`Axiom ~ty:cty
                ~energy:Potential;
              (* Then we extend the context by an alias for that metavariable, and continue to the next one. *)
              let tm = eval_term (Ctx.env ctx) (Meta (meta, Global_meta, Kinetic)) in
              let actx =
                Ctx.ext_alias ~dirt:(dirt_of_meta meta) ctx (Modality.id mode) x
                  { tm; ty = Lazy.from_val ety } in
              Letrec_meta { name = x; meta; ty = cty } :: make_letrec_metas block actx tel vtms))
  | Same _, _ -> fatal (Anomaly "shared types in let-rec")

(* Check the bound terms of a let-rec.  Since they all depend on each other mutually, each is checked in the context of the let-rec extended by aliases for all of the variables, which refer directly to their metavariables, so that its checked term lives in the context of the metavariables and can be its definition directly. *)
and check_letrec_bindings : type mode a b c ac.
    (mode, a, b) Ctx.t ->
    (a, c, ac) Fwn.bplus ->
    ((mode, b) letrec_meta, c) Vec.t ->
    (ac check located, c) Vec.t ->
    unit =
 fun ctx ac metas vs ->
  let mode = Ctx.mode ctx in
  (* We rebuild the context of aliases for each bound term, since the "dirt" of each alias depends on whether its metavariable has been defined yet (see dirt_of_meta).  While a value is being checked, its metavariable and those of the later ones are still undefined, so references to them count as recursive occurrences. *)
  let rec aliases : type ai ci.
      (mode, ai, b) Ctx.t ->
      (ai, ci, ac) Fwn.bplus ->
      ((mode, b) letrec_meta, ci) Vec.t ->
      (mode, ac, b) Ctx.t =
   fun actx ac metas ->
    match (ac, metas) with
    | Zero, [] -> actx
    | Suc ac, Letrec_meta { name; meta; ty } :: metas ->
        let tm = eval_term (Ctx.env actx) (Meta (meta, Global_meta, Kinetic)) in
        let ty = eval_term (Ctx.env actx) ty in
        aliases
          (Ctx.ext_alias ~dirt:(dirt_of_meta meta) actx (Modality.id mode) name
             { tm; ty = Lazy.from_val ty })
          ac metas in
  (* We have to use a local recursive function here becuase we rebuild the *entire* context in each case using the original [ac], but the values of [a] and [c] change through the recursion. *)
  let rec go : type ci. ((mode, b) letrec_meta, ci) Vec.t -> (ac check located, ci) Vec.t -> unit =
   fun these vs ->
    match (these, vs) with
    | [], [] -> ()
    | Letrec_meta { meta; ty; _ } :: these, v :: vs ->
        (* Note that this is the same function call each time through, with arguments that don't change; it just produces different results because each case ends with a [Global.set_meta]. *)
        let tmctx = aliases ctx ac metas in
        let ty = eval_term (Ctx.env ctx) ty in
        let tmstatus = Potential (Meta (meta, Ctx.env ctx), Emp, fun tm -> tm) in
        (* The bound value is checked in an occurrence-analysis scope, and the verdict is recorded on the metavariable, whence dirt_of_meta reads it as the "dirt" of the corresponding alias or variable. *)
        let cv, recursion =
          Positivity.scope @@ fun () ->
          (* If the value fails to typecheck, we define the metavariable to be a failed term, so that the other values and the body can still use its type, but anything that needs its value fails silently.  (If the type of this variable failed, then so does checking its value against it, unless the value synthesizes, in which case we can still report errors in it.) *)
          Reporter.mortalize ~fallback:(fun () -> Term.Failed Potential) @@ fun () ->
          check tmstatus tmctx v ty in
        Global.set_meta meta ~recursion cv;
        go these vs in
  go metas vs

(* Extend a context by variables let-bound to the metavariables of a let-rec, in which to check its body, returning also the corresponding wrapping of the checked body in let-bindings.  Since the metavariables live in the context of the let-rec, in each binding we weaken the metavariable to the current context. *)
and letrec_body_ctx : type mode a b c ac b' s.
    (mode, D.zero, b) env ->
    (mode, a, b') Ctx.t ->
    (a, c, ac) Fwn.bplus ->
    (b, mode, mode Modality.id, mode, b') plus_with_locks ->
    ((mode, b) letrec_meta, c) Vec.t ->
    (mode, ac, b', s) letrec_body_ctx =
 fun env ctx ac plus metas ->
  let mode = Ctx.mode ctx in
  let modality = Modality.id mode in
  match (ac, metas) with
  | Zero, [] -> Letrec_body_ctx (ctx, fun tm -> tm)
  | Suc ac, Letrec_meta { name; meta; ty } :: metas ->
      let tm = eval_term env (Meta (meta, Global_meta, Kinetic)) in
      let ty = eval_term env ty in
      let newctx =
        Ctx.ext_let ~dirt:(dirt_of_meta meta) ctx modality name { tm; ty = Lazy.from_val ty } in
      let newplus = plus_with_locks_dim plus D.zero (Modality.filter_zero modality) in
      let (Letrec_body_ctx (bodyctx, wrap)) = letrec_body_ctx env newctx ac newplus metas in
      let v = weaken_gen (plus_no_lock mode) (Meta (meta, Global_meta, Kinetic)) plus in
      Letrec_body_ctx
        (bodyctx, fun body -> Let (name, Modal (modality, plus_no_lock mode, v), wrap body))

(* A let-only is checked with all its parts kinetic: the bound terms, and the body, which must synthesize.  We check its clauses to get an environment of their values in the ambient context, of the dimension k given by the user, and a context of free variables for the body, which doesn't extend the ambient one.  The type of the body is then transported to the ambient context by reading it back and evaluating it, at that dimension, in that environment. *)
and synth_letonly : type mode a b k e.
    (mode, a, b) Ctx.t ->
    k D.t ->
    (a, e) Raw.letonly_clauses ->
    e synth located ->
    (mode, b, kinetic) term * (mode, kinetic) value =
 fun ctx k clauses body ->
  let (Checked_letonly_clauses (type eb) ((tmenv, venv, bodyctx) : _ * _ * (mode, e, eb) Ctx.t)) =
    check_letonly_clauses ctx k clauses in
  let status : (mode, _, kinetic) status = Kinetic in
  Annotate.ctx status bodyctx (locate_opt body.loc (Synth body.value));
  let sbody, sbodyty = synth status bodyctx body in
  let sbodyty = readback_val bodyctx sbodyty in
  ( Letonly
      { termctx = readback_ctx bodyctx; env = tmenv; tm = sbody; ty = sbodyty; abbreviable = false },
    type_of_eval venv sbody sbodyty )

(* Check the clauses of a let-only.  The ambient context given is that of the rightmost bound term.  To get the ambient context of the bound terms to the left of a lock or key clause, we peel locks off it as for a key applied to a term, so we recurse through the clauses from right to left; but the actual checking happens as the recursion returns, from left to right. *)
and check_letonly_clauses : type mode a b k e.
    (mode, a, b) Ctx.t ->
    k D.t ->
    (a, e) Raw.letonly_clauses ->
    (mode, b, k, e) checked_letonly_clauses =
 fun ctx k clauses ->
  match clauses with
  | No_clauses ->
      let mode = Ctx.mode ctx in
      Checked_letonly_clauses (Emp (mode, k), Emp (mode, k), Ctx.empty mode)
  | Clause (clauses, x, modality, rty, tm) ->
      let (Checked_letonly_clauses (tmenv, venv, bodyctx)) = check_letonly_clauses ctx k clauses in
      check_letonly_clause ctx bodyctx venv tmenv x modality rty tm
  | Lock_clause (clauses, lock) -> (
      (* The bound terms to the left of a lock are checked in the ambient context with a matching lock, and everything after it, removed.  Their environments and the body context are then locked by it. *)
      match Modality.of_name_src lock.value (Ctx.mode ctx) with
      | Error e -> modality_fatal "let-only lock" (e :> modality_error)
      | Ok (Wrap modality) -> (
          match find_plus_with_locks (Ctx.tctx ctx) modality with
          | Some (Found_plus_with_locks plus_tgt) ->
              let newctx = Ctx.remove_locks_weakened ctx (Hidden_variable `Lock) plus_tgt in
              let (Checked_letonly_clauses (tmenv, venv, bodyctx)) =
                check_letonly_clauses newctx k clauses in
              let (Locked (plus, bodyctx)) = Ctx.lock bodyctx modality in
              Checked_letonly_clauses
                (lock_term_env tmenv plus_tgt plus, lock_env venv plus, bodyctx)
          | None ->
              let (Wrap ctx_lock) = Ctx.total_locks ctx in
              fatal ?loc:lock.loc (Letonly_lock_mismatch (modality, ctx_lock))))
  | Key_clause (clauses, keyname) -> (
      (* As for a key applied to a term, the bound terms to the left of a key are checked in the ambient context with locks matching the key's vertical target replaced by its vertical source.  Their values are then acted on by the key. *)
      match Modalcell.of_name (Ctx.mode ctx) keyname with
      | Ok (Wrap cell) -> (
          match find_plus_with_locks (Ctx.tctx ctx) (Modalcell.vtgt cell) with
          | Some (Found_plus_with_locks plus_tgt) ->
              let (Replaced (newctx, plus_src)) =
                Ctx.replace_locks ctx (Hidden_variable `Key) plus_tgt (Modalcell.vsrc cell) in
              let (Checked_letonly_clauses (tmenv, venv, bodyctx)) =
                check_letonly_clauses newctx k clauses in
              Checked_letonly_clauses
                (Prekey { env = tmenv; cell; plus_src; plus_tgt }, prekey_env venv cell, bodyctx)
          | None ->
              let (Wrap ctx_lock) = Ctx.total_locks ctx in
              fatal ?loc:keyname.loc (Key_mismatch (cell, ctx_lock)))
      | Error e -> modalcell_fatal "let-only key" (e :> modality_error))

(* Check an ordinary clause of a let-only: first the type, in the context of the previous variables only, and then the bound term, in the ambient context, at an instantiation of that type evaluated at the previous bound terms.  The new variable is free in the body context, but its bindings record the occurrence-analysis verdict of its bound term as their "dirt", as for an ordinary let-bound variable, so that occurrences of currently-being-defined constants in the bound term are detected if the variable is used. *)
and check_letonly_clause : type mode a b ea eb k.
    (mode, a, b) Ctx.t ->
    (mode, ea, eb) Ctx.t ->
    (mode, k, eb) Value.env ->
    (mode, b, k, eb) Term.env ->
    string option ->
    string located list located ->
    ea check located ->
    a check located ->
    (mode, b, k, ea N.suc) checked_letonly_clauses =
 fun ctx bodyctx venv tmenv x modality rty tm ->
  match Modality.of_name_tgt (Ctx.mode ctx) modality.value with
  | Error e -> modality_fatal "checking let-only" (e :> modality_error)
  | Ok (Wrap modality) -> (
      if not (Modality.tangible modality) then fatal (Intangible_modality modality);
      let (Locked (plus, lbodyctx)) = Ctx.lock bodyctx modality in
      let (Letonly_type (cty, tyargs)) = check_letonly_type lbodyctx rty in
      (* The variable is a cube whose dimension n is that of its type, which (as for a higher pi-type) must be stable under filtering by its modality. *)
      let n = TubeOf.out tyargs in
      let (Has_filter nfilter) = Modality.filter modality n in
      match D.compare (Modality.filtered n nfilter) n with
      | Neq ->
          fatal ?loc:rty.loc
            (Invalid_higher_letonly "dimension of variable is not stable under its modality")
      | Eq ->
          let ety = eval_term (Ctx.env lbodyctx) cty in
          let edoms =
            TubeOf.plus_cube
              (TubeOf.mmap { map = (fun _ [ x ] -> x.tm) } [ tyargs ])
              (CubeOf.singleton ety) in
          (* The bound term lives in the ambient context locked by the modality.  Its dimension is that of the variable plus that of the environment filtered by the modality, and it belongs to an instantiation of the type evaluated in the environment of the previous bound terms reduced to that filtered dimension. *)
          let (Locked (aplus, lctx)) = Ctx.lock ctx modality in
          let k = dim_env venv in
          let (Has_filter kfilter) = Modality.filter modality k in
          let m = Modality.filtered k kfilter in
          let (Plus m_n) = D.plus n in
          let aenv = act_env venv (opt_op_of_opt_sface (Modality.sface_of_filter k kfilter)) in
          let vty = eval_term (lock_env aenv plus) cty in
          let (ctm, args), dirt =
            Positivity.scope @@ fun () -> check_letonly_term lctx (D.plus_out m m_n) tm vty in
          (* The boundary of the bound term, together with the term itself, form the cube in the environment. *)
          let venv : (mode, k, (eb, _) snoc) Value.env =
            Ext
              {
                env = venv;
                plus = m_n;
                filter = kfilter;
                filtered = nfilter;
                values =
                  `Lazy
                    (TubeOf.plus_cube
                       (TubeOf.mmap { map = (fun _ [ x ] -> ready (Val x.tm)) } [ args ])
                       (CubeOf.singleton (lazy_eval (Ctx.env lctx) ctm)));
              } in
          let tmenv : (mode, b, k, (eb, _) snoc) Term.env =
            Ext
              {
                env = tmenv;
                plus = m_n;
                filter = kfilter;
                filtered = nfilter;
                values =
                  Modal
                    ( modality,
                      aplus,
                      TubeOf.plus_cube
                        (TubeOf.mmap { map = (fun _ [ x ] -> readback_nf lctx x) } [ args ])
                        (CubeOf.singleton ctm) );
              } in
          let _, newnfs = dom_vars bodyctx modality edoms in
          CubeOf.miter { it = (fun _ [ b ] -> Ctx.Binding.set_dirt b dirt) } [ newnfs ];
          let newbodyctx = Ctx.cube_vis bodyctx nfilter x newnfs in
          Checked_letonly_clauses (tmenv, venv, newbodyctx))

(* Check the type of a let-only variable.  If it synthesizes, its type can be any fully instantiated universe, of some dimension n, in which case the variable will be an n-dimensional cube; otherwise it must check against the 0-dimensional universe. *)
and check_letonly_type : type mode a b.
    (mode, a, b) Ctx.t -> a check located -> (mode, b) letonly_type =
 fun ctx ty ->
  let mode = Ctx.mode ctx in
  match ty.value with
  | Synth sty -> (
      let cty, tyty = synth Kinetic ctx { value = sty; loc = ty.loc } in
      match view_type tyty "type of let-only variable" with
      | Canonical (_, UU _, ins, tyargs) ->
          let Eq = eq_of_ins_zero ins in
          Letonly_type (cty, tyargs)
      | _ -> (
          match retrying (fun () -> subtype_of ctx tyty (universe mode D.zero)) with
          | Ok () -> Letonly_type (cty, TubeOf.empty D.zero)
          | Error _ ->
              fatal ?loc:ty.loc (Universe_expected (`Synth, "let-only variable", PVal (ctx, tyty))))
      )
  | _ -> Letonly_type (check Kinetic ctx ty (universe mode D.zero), TubeOf.empty D.zero)

(* Check the bound term of a let-only clause, which must belong to an instantiation of the given uninstantiated type of dimension mn, returning it along with the instantiation arguments, which form its boundary.  If mn is zero, there are no instantiation arguments and we can just check it; but otherwise it must synthesize, and we read the arguments off its synthesized type. *)
and check_letonly_term : type mode a b mn.
    (mode, a, b) Ctx.t ->
    mn D.t ->
    a check located ->
    (mode, kinetic) value ->
    (mode, b, kinetic) term * (D.zero, mn, mn, mode normal) TubeOf.t =
 fun ctx mn tm ty ->
  match (D.compare_zero mn, tm.value) with
  | Zero, _ -> (check Kinetic ctx tm ty, TubeOf.empty D.zero)
  | Pos _, Synth stm -> (
      let ctm, sty = synth Kinetic ctx { value = stm; loc = tm.loc } in
      let (Full_tube tyargs) = get_tyargs sty "bound term of let-only" in
      match D.factor (TubeOf.out tyargs) mn with
      | None ->
          fatal ?loc:tm.loc
            (Invalid_higher_letonly
               (Printf.sprintf
                  "bound term has a type of dimension %s, which isn't an instantiation of a type of dimension %s"
                  (string_of_dim0 (TubeOf.out tyargs))
                  (string_of_dim0 mn)))
      | Some (Factor mn_l) ->
          (* The instantiation arguments that we need are the last ones applied, which come first in the tube. *)
          let args, _ = TubeOf.split (D.zero_plus mn) mn_l tyargs in
          let expected = inst ty args in
          (check_synthesized ctx ctm sty expected tm.loc, args))
  | Pos _, _ -> fatal ?loc:tm.loc (Nonsynthesizing "bound term of higher-dimensional let-only")

(* The "dirt" of a context variable bound to a let-rec metavariable: if the metavariable is still undefined, it is currently being defined, so a reference to it is a recursive occurrence; once it is defined, we use the recursion verdict that was recorded when its value was checked. *)
and dirt_of_meta : type mode x a s. (mode, x, a, s) Meta.t -> Positivity.recursion =
 fun meta ->
  let df = Global.find_meta meta in
  match df.tm with
  | `Defined _ -> df.recursion
  | `Axiom | `Undefined -> `Recursive

(* Check a match statement without an explicit motive supplied by the user.  This means if the discriminee is a well-behaved variable, it can be a variable match; otherwise it reverts back to a non-dependent match. *)
and check_implicit_match : type mode a b.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    a synth located ->
    string located list located option ->
    (Constr.t, a branch) Abwd.t ->
    a refutables option ->
    bool ref located list ->
    (mode, kinetic) value ->
    (mode, b, potential) term =
 fun status ctx tm window_name brs refutables highers motive ->
  (* If the discriminee isn't a variable at all, we will pass off to checking a nondependent match using this function. *)
  let fallback () =
    let (Wrap window) = get_window (Ctx.mode ctx) window_name in
    let (Locked (plus, wctx)) = Ctx.lock ctx window in
    let stm, varty = synth Kinetic wctx tm in
    check_nondep_match status ctx stm varty window plus brs None highers motive tm.loc in
  (* We look up the discriminee to check whether it is an unlocked free variable and get its De Bruijn level, its type, and its checked-index. *)
  match tm with
  | { value = Var ix; loc } -> (
      (* If it is locked, invalidly modally annotated, a field-access variable, or let-bound, we will also fall back to a nondependent match, but with a hint message since the user may have been expecting a variable match. *)
      let plain_fallback = fallback in
      let fallback reason arg =
        emit ?loc (Matching_wont_refine (reason, Some arg));
        fallback () in
      match Ctx.lookup ctx ix with
      (* An alias isn't a variable, so it can't be matched against. *)
      | Aliased _ -> plain_fallback ()
      | Found
          (Lookup { result; value = { tm = _; ty = varty }; dirt; modality; filter; insert; plus })
        -> (
          (* This is a use of the variable, so we record its dirt for any active occurrence-analysis scope. *)
          Positivity.record dirt;
          let (Plus_with_locks (comp, locks)) = plus in
          let lock = Locks.cod locks in
          (* For a variable match, the variable cannot be locked. *)
          match (comp, locks) with
          | Suc _, Suc _ -> fallback "discriminee is locked" (PModality lock)
          | Zero, Zero _ -> (
              (* The modal annotation on the variable must match the window modality *if* that was given. *)
              (match window_name with
              | None -> ()
              | Some w -> (
                  match Modality.of_name_tgt (Ctx.mode ctx) w.value with
                  | Error e -> modality_fatal "checking let-in" (e :> modality_error)
                  | Ok (Wrap window) -> (
                      match Modality.compare window modality with
                      | Eq -> ()
                      | Neq ->
                          fatal
                            (Modality_mismatch (`User, "checking implicit match", window, modality))
                      )));
              let (Locked (plus, lctx)) = Ctx.lock ctx modality in
              let iplus = plus_with_locks_of_plus_lock plus in
              (* For a variable match, the variable must not be let-bound to a value or be a field access variable. *)
              match result with
              | `Field (_, field) -> fallback "discriminee is record field" (PField field)
              | `Var (None, fa) ->
                  fallback "discriminee is let-bound"
                    (PTerm (lctx, Var (Index (insert, fa, filter, iplus))))
              | `Var (Some level, fa) ->
                  (* In this case we do have a valid variable match. *)
                  let index = Index (insert, fa, filter, iplus) in
                  with_loc loc (fun () ->
                      Annotate.ctx status ctx (locate_opt loc (Synth (Var ix)));
                      Annotate.ty lctx (Lazy.force varty);
                      Annotate.tm lctx (Term.Var index));
                  check_var_match status ctx level index (Lazy.force varty) modality plus brs
                    refutables highers motive loc)))
  | _ -> fallback ()

(* This subroutine iterates through the branches of a non-refining match, checking them all in an appropriate context against the same motive.  Since a non-dependent match might be either checking or synthesizing, the motive can be obtained in two ways, either supplied by the caller directly, or deduced from a branch whose body synthesizes.  We abstract away from this variation by having the caller of this subroutine supply a callback (of type match_motive) that computes a motive from the list of merged branches (see merge_branches).  Since in the process it might also try synthesizing one or more of the branches, it has to also return a list of errors, a list of already-typechecked branches, and the list of branches remaining to check.  Moreover, in the case of a dependent match when the *user* has specified a dependent motive, that motive has to be specialized differently in each branch; we abstract away from that by having the callback return an abstract type which another callback can specialize in each branch. *)
and check_match_branches : type dom window mode a b bm.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    (dom, bm, kinetic) term ->
    (dom, kinetic) value ->
    (dom, window, mode) Modality.t ->
    (b, mode, window, dom, bm) plus_lock ->
    (Constr.t, a branch) Abwd.t ->
    int located option ->
    bool ref located list ->
    Asai.Range.t option ->
    (dom, window, mode, a, b) match_motive ->
    (mode, b, potential) term * (mode, kinetic) value option =
 fun status ctx tm varty window plus_lock brs i highers loc (Motive callbacks) ->
  (* We look up the type of the discriminee, which must be a datatype, without any degeneracy applied outside, and at the same dimension as its instantiation. *)
  retry_if_stuck varty;
  match view_type varty "check_match_branches" with
  | Canonical
    (* Data always has intrinsic dimension zero, but it seems that the syntax for binding type variables in a GADT match can't take that into account.  So we have to give "zero" a name here, and two different names for m. *)
      (type hmode d_zero m m')
      (( name,
         Data
           (type j ij)
           ({ dim; indices = Filled indices; constrs = data_constrs; tyfam; recursive; hints = _ } :
             (_, _, j, ij) data_args),
         ins,
         inst_args ) :
        (hmode, kinetic) head
        * (dom, m, d_zero) canonical
        * (m', m, d_zero) insertion
        * (D.zero, m', m', dom normal) TubeOf.t) ->
      (* But we can immediately identify the two different m's. *)
      let Eq = eq_of_ins_zero ins in
      check_window_transparency window data_constrs recursive;
      (* The argument 'i' counts the *number* of arguments to a motive in a match that was made explicitly non-dependent as in "match x return _ _ ↦ _".  In this case, we really don't care *what* the instantiation arguments are, and we really don't care what the indices are either except to check there are the right number of them.  This is because in the non-dependent case, we are just applying a recursor to a value, so we don't need to know that the indices and instantiation arguments are variables; in the branches they will be whatever they will be, but we don't even need to *know* what they will be because the output type isn't getting refined either. *)
      (match i with
      | Some { value; loc } ->
          (* +1 for the argument belonging to the datatype itself *)
          let needed = Fwn.to_int (Vec.length indices) + 1 in
          if value <> needed then fatal ?loc (Wrong_number_of_arguments_to_motive needed)
      | None -> ());
      (* We start with a preprocesssing step that pairs each user-provided branch with the corresponding constructor information from the datatype. *)
      let user_branches = merge_branches name window brs data_constrs in
      (* We use the callback to get the motive and other data.  This might typecheck some of the branches, if it is a synthesizing match. *)
      let motive, branches, check_branches = callbacks.get dim user_branches tyfam in
      (* If the match is synthesizing, at this point we can already compute what its output type will be.  We do it now so that the computation has any desired side effects, notably (in the dependent case) passing it to the ?synthed callback before any matches are checked. *)
      let synthed_type = Option.map (callbacks.return indices inst_args) motive in
      (* The checked motive term, if the user wrote one, to be stored in the match for display.  Otherwise, this match is non-dependent (implicitly dependent matches are checked by check_var_match instead). *)
      let motive_tm =
        match Option.bind motive callbacks.motive_term with
        | Some motive -> `Explicit motive
        | None -> `Nondep in
      (* Now we iterate through the remaining constructors, typechecking the corresponding branches and inserting them in the match tree. *)
      let branches =
        List.fold_left
          (fun branches
               (constr, (Checkable_branch { xs; body; env; ty } : (dom, a, m) checkable_branch)) ->
            (* A branch for a constructor that failed to typecheck fails dependently, whether or not the user supplied it. *)
            if is_failed ty then branches |> Constr.Map.add constr Term.Failed_branch
            else
              (* Create new De-Bruijn-level variables for the pattern variables to which the constructor is applied, and add corresponding De-Bruijn-index variables to the context.  The types of those variables are the domains of the constructor's function-type, evaluated at the closure environment 'env' and the previous new variables (this is what ext_pi does, walking that pi-type).  For a higher-dimensional match, the new variables come with their boundaries in n-dimensional cubes.  We also read this branch's type indices off the residual output type. *)
              let (Ext_pi { ctx = newctx; values = newvars; normals = newnfs; annotate; comp; out })
                  =
                ext_pi ctx window env xs (eval_term env ty) in
              let index_vals = indices_of_out "match branch" out dim (Vec.length indices) in
              let perm = id_perm in
              let status =
                make_match_status status window plus_lock tm dim motive_tm branches annotate comp
                  None perm constr in
              (* Recurse into the "body" of the branch.  We catch errors and accumulate them so that later branches can continue to be checked and produce their own errors even if earlier ones fail, recording this branch as failed. *)
              Reporter.mortalize ~fallback:(fun () ->
                  branches |> Constr.Map.add constr Term.Failed_branch)
              @@ fun () ->
              match (body, motive) with
              (* In the synthesizing case, we might still have no motive, if all the synthesis failed.  In that case, the only reason we're going through this is to annotate the contexts of each branch. *)
              | Some body, None ->
                  Annotate.ctx status newctx body;
                  branches |> Constr.Map.add constr Term.Failed_branch
              | Some body, Some motive ->
                  let cmotive = callbacks.use motive constr dim index_vals newvars in
                  let cbody = check status newctx body cmotive in
                  branches
                  |> Constr.Map.add constr (Term.Branch { annotate; comp; perm; tm = cbody })
              (* If there is no body, the user omitted this constructor, which is valid if and only if one of the pattern variables belongs to an empty type and can be refuted. *)
              | None, _ -> (
                  match empty_witness newctx newnfs with
                  | Ok tm ->
                      branches |> Constr.Map.add constr (Term.Branch { annotate; comp; perm; tm })
                  | Error err ->
                      Mbwd.miter (fun [ e ] -> emit e) [ err ];
                      mortal (Missing_constructor_in_match constr);
                      branches |> Constr.Map.add constr Term.Failed_branch))
          branches check_branches in
      (* Finally, we check that all the abstractions used the correct symbol ↦ or ⤇ *)
      List.iter
        (fun b ->
          if not !(b.value) then mortal ?loc:b.loc (Zero_dimensional_cube_abstraction "match"))
        highers;
      let display =
        match synthed_type with
        | None -> None
        | Some ty -> Some (readback_ctx ctx, readback_val ctx ty) in
      ( Term.Match { tm; window; plus_lock; dim; motive = motive_tm; branches; display },
        synthed_type )
  | _ ->
      let (Locked (_, lctx)) = Ctx.lock ctx window in
      fatal ?loc (Matching_on_nondatatype (PVal (lctx, varty)))

(* Check a non-dependent match against a specified type. *)
and check_nondep_match : type dom window mode a b bm.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    (dom, bm, kinetic) term ->
    (dom, kinetic) value ->
    (dom, window, mode) Modality.t ->
    (b, mode, window, dom, bm) plus_lock ->
    (Constr.t, a branch) Abwd.t ->
    int located option ->
    bool ref located list ->
    (mode, kinetic) value ->
    Asai.Range.t option ->
    (mode, b, potential) term =
 fun status ctx tm varty window plus_lock brs i highers motive loc ->
  let result, _ =
    check_match_branches status ctx tm varty window plus_lock brs i highers loc
      (* Since the motive is already given, the callback can just return it. *)
      (Motive
         {
           get = (fun _ user_branches _ -> (Some motive, Constr.Map.empty, user_branches));
           use = (fun x _ _ _ _ -> x);
           return = (fun _ _ x -> x);
           motive_term = (fun _ -> None);
         }) in
  result

(* Try to synthesize a type from all the branches.  If any succeed, check the remaining branches against that synthesized type. *)
and synth_nondep_match : type mode a b.
    ?synthed:((mode, kinetic) value -> unit) ->
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    a synth located ->
    string located list located option ->
    (Constr.t, a branch) Abwd.t ->
    bool ref located list ->
    int located option ->
    (mode, b, potential) term * (mode, kinetic) value =
 fun ?synthed status ctx tm window_name brs highers i ->
  (* First we synthesize the discriminee.  If that fails, we give up completely, as we don't even have a context in which to try synthesizing the branches. *)
  match get_window (Ctx.mode ctx) window_name with
  | Wrap (type dom window) (window : (dom, window, mode) Modality.t) -> (
      let (Locked (plus_lock, lctx)) = Ctx.lock ctx window in
      let (tm, varty), loc = (synth Kinetic lctx tm, tm.loc) in
      (* Now we define the callback that will try to synthesize a motive from one of the branches. *)
      let get : type m.
          m D.t ->
          (Constr.t * (dom, a, m) checkable_branch) list ->
          (dom, kinetic) lazy_eval ->
          (mode, kinetic) value option
          * (mode, b, m) Term.branch Constr.Map.t
          * (Constr.t * (dom, a, m) checkable_branch) list =
       fun dim user_branches _ ->
        (* We split the branches into the synthesizing and non-synthesizing ones. *)
        let synth_branches, check_branches =
          List.partition_map
            (fun (c, (Checkable_branch { xs; body; env; ty } as cb)) ->
              match body with
              | Some { value = Synth sbody; loc } ->
                  let body = locate_opt loc sbody in
                  Left (c, Synthable_branch { xs; body; env; ty })
              | _ -> Right (c, cb))
            user_branches in
        (* We iterate through the synthesizing branches looking for the first one that succeeds at synthesizing, performing mortal errors for the ones that fail. *)
        let rec find_synthing_branch = function
          | [] -> (None, Constr.Map.empty, [])
          | (constr, (Synthable_branch { ty; _ } : (dom, a, m) synthable_branch)) :: brs
            when is_failed ty ->
              (* A branch for a constructor that failed to typecheck fails dependently. *)
              let motive, branches, brs = find_synthing_branch brs in
              (motive, branches |> Constr.Map.add constr Term.Failed_branch, brs)
          | (constr, (Synthable_branch { xs; body; env; ty } : (dom, a, m) synthable_branch)) :: brs
            ->
              (* This is the same preprocessing that's done for checking branches in check_match_branches. *)
              let (Ext_pi { ctx = newctx; annotate; comp; _ }) =
                ext_pi ctx window env xs (eval_term env ty) in
              let perm = id_perm in
              let status =
                make_match_status status window plus_lock tm dim `Nondep Constr.Map.empty annotate
                  comp None perm constr in
              Annotate.ctx status newctx (locate_opt body.loc (Synth body.value));
              (* Trap errors and accumulate them, recording this branch as failed and going on to look for other synthesizing branches. *)
              Reporter.mortalize ~fallback:(fun () ->
                  let motive, branches, brs = find_synthing_branch brs in
                  (motive, branches |> Constr.Map.add constr Term.Failed_branch, brs))
              @@ fun () ->
              (* If the branch successfully synthesizes a type, it is the type of the entire match, so we pass in the ?synthed callback.  Importantly, therefore, the callback gets called before any other branches are typechecked.  However, that type is only valid for the whole match if it doesn't depend on the pattern variables.  We check that by reading it back into the original context, as soon as it is known.  Thus we pass our own ?synthed callback unconditionally to do this, and also call the caller's ?synthed if it exists. *)
              let synthed sty =
                ( Reporter.try_with ~fatal:(fun d ->
                      match d.message with
                      | No_such_level _ ->
                          fatal ?loc:d.explanation.loc
                            (Invalid_synthesized_type
                               ("synthesizing branch of match", PVal (newctx, sty)))
                      | _ -> fatal_diagnostic d)
                @@ fun () -> ignore (readback_val ctx sty) );
                Option.iter (fun f -> f sty) synthed in
              let sbr, sty = synth ~synthed status newctx body in
              (* Finally, if we found a synthesizing branch that works, return the synthesized type, the accumulated errors, the successful typechecked branch, and the remaining synthesizing branches.  We don't need to deal again with any of the ones we've visited before the one that succeeded, as they all must have errored in order to get here, and we've accumulated their errors. *)
              ( Some sty,
                Constr.Map.singleton constr (Term.Branch { annotate; comp; perm; tm = sbr }),
                brs ) in
        (* We look for a synthesizing branch among those the user wrote, since a branch that was dropped by merge_branches (e.g. for a nonexistent constructor) has already been reported. *)
        if
          not
            (Bwd.exists
               (fun (_, Raw.Branch (_, _, body)) ->
                 match body.value with
                 | Synth _ -> true
                 | _ -> false)
               brs)
        then mortal (Nonsynthesizing "match without synthesizing branches");
        let motive, branches, synth_branches = find_synthing_branch synth_branches in
        (* We put the remaining synthesizing branches back on the front of the checking ones, and return them. *)
        let check_branches =
          List.fold_right
            (fun (c, Synthable_branch { xs; body; env; ty }) cbs ->
              let body = Some { value = Synth body.value; loc = body.loc } in
              (c, Checkable_branch { xs; body; env; ty }) :: cbs)
            synth_branches check_branches in
        (motive, branches, check_branches) in
      (* Now using that callback, we pass off to the subroutine.  Since this match is non-dependent, the "use" and "return" callbacks can just return the type we have computed by synthesizing a branch. *)
      let result, motive =
        check_match_branches status ctx tm varty window plus_lock brs i highers loc
          (Motive
             {
               get;
               use = (fun x _ _ _ _ -> x);
               return = (fun _ _ x -> x);
               motive_term = (fun _ -> None);
             }) in
      match motive with
      | None ->
          (* If we didn't get a type, we can't proceed.  But every synthesizing branch failed, either with an error that was reported mortally, or because its constructor failed, so this failure is a consequence of those. *)
          fatal (Dependent "synth_nondep_match")
      | Some motive -> (result, motive))

(* Check a dependently typed match, with motive supplied by the user.  (Thus we have to typecheck the motive as well.)  *)
and synth_dep_match : type mode a b.
    ?synthed:((mode, kinetic) value -> unit) ->
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    a synth located ->
    string located list located option ->
    (Constr.t, a branch) Abwd.t ->
    bool ref located list ->
    a check located ->
    (mode, b, potential) term * (mode, kinetic) value =
 fun ?synthed status ctx tm window_name brs highers motive ->
  (* We synthesize the type of the discriminee, which must be a datatype, without any degeneracy applied outside, and at the same dimension as its instantiation. *)
  match get_window (Ctx.mode ctx) window_name with
  | Wrap window -> (
      let (Locked (plus_lock, lctx)) = Ctx.lock ctx window in
      let (tm, varty), loc = (synth Kinetic lctx tm, tm.loc) in
      let result, result_ty =
        check_match_branches status ctx tm varty window plus_lock brs None highers loc
          (* In this case when the motive is dependent, the definition of the motive callbacks is more involved. *)
          (Motive
             {
               get =
                 (fun _ user_branches tyfam ->
                   (* We typecheck the motive against the type of type families over the datatype and its indices.  Constructing this type of type families is what "motive_of_family" does. *)
                   let tyfam = nf_of_neu (force_eval_term tyfam) "synth_dep_match" in
                   let emotivety =
                     eval_term (Ctx.env ctx)
                       (motive_of_family ctx window tyfam.tm (Lazy.force tyfam.ty)) in
                   let cmotive = check Kinetic ctx motive emotivety in
                   let emotive = eval_term (Ctx.env ctx) cmotive in
                   (* Note that the motive object here is a *type family* value, not a single type.  Therefore, the "use" and "return" callbacks have to apply that function to appropriate arguments.  We keep the checked term alongside it, to be stored in the Match for display. *)
                   (Some (cmotive, emotive), Constr.Map.empty, user_branches));
               use =
                 (fun (_, emotive) constr dim index_vals newvars ->
                   (* To get the type at which to typecheck the body of a branch, we apply the general dependent motive to the indices of this constructor (read off from its output type by the caller), its boundaries, and itself.  We compute the constructor and its boundaries.  TODO: Rather than building a cube and then immediately traversing it, it would be more efficient to call a function that just traverses all faces of some dimension. *)
                   let constr_vals =
                     CubeOf.build dim
                       {
                         build =
                           (fun fa ->
                             Value.Constr
                               ( constr,
                                 dom_sface fa,
                                 List.map
                                   (fun (Value.Modal (mu, s)) ->
                                     let (Filter_sface (fb, mu')) = Modality.filter_sface mu fa in
                                     Value.Modal (mu', CubeOf.subcube fb s))
                                   newvars ));
                       } in
                   (* Finally, we apply the motive to all of these arguments. *)
                   let result = Vec.fold_left (apply_singleton_nfs window) emotive index_vals in
                   apply_singletons window result constr_vals);
               return =
                 (fun indices inst_args (_, emotive) ->
                   (* We compute the output type of the match by applying the dependent motive to the discriminee's indices, boundary, and itself. *)
                   let result = Vec.fold_left (apply_singleton_nfs window) emotive indices in
                   let result = apply_singleton_tube_nfs window result inst_args in
                   let sty =
                     apply_term result (Modality.filter_zero window)
                       (CubeOf.singleton (eval_term (Ctx.env lctx) tm)) in
                   (* Now we've computed this type, we pass it off to the ?synthed callback. *)
                   Option.iter (fun f -> f sty) synthed;
                   sty);
               motive_term = (fun (cmotive, _) -> Some cmotive);
             }) in
      match result_ty with
      | None -> fatal (Anomaly "synth_dep_match: no type of match but no errors")
      | Some result_ty -> (result, result_ty))

(* Check a match against a well-behaved variable, which can only appear in a case tree and refines not only the goal but the context (possibly with permutation).  This duplicates some of the code from check_match_branches, but it is doing so many other things as well that I haven't tried to unify them. *)
and check_var_match : type dom modality mode a b bm.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    level ->
    (dom, bm) index ->
    (dom, kinetic) value ->
    (dom, modality, mode) Modality.t ->
    (b, mode, modality, dom, bm) plus_lock ->
    (Constr.t, a branch) Abwd.t ->
    a refutables option ->
    bool ref located list ->
    (mode, kinetic) value ->
    Asai.Range.t option ->
    (mode, b, potential) term =
 fun status ctx level index varty window plus brs refutables highers motive loc ->
  (* We look up the type of the discriminee, which must be a datatype, without any degeneracy applied outside, and at the same dimension as its instantiation. *)
  retry_if_stuck varty;
  match view_type varty "check_var_match" with
  | Canonical
      (type hmode mn m n)
      (( name,
         Data
           (type j ij)
           ({
              dim;
              indices = Filled var_indices;
              constrs = data_constrs;
              recursive;
              tyfam;
              hints = _;
            } :
             (_, _, j, ij) data_args),
         ins,
         inst_args ) :
        (hmode, kinetic) head * (dom, m, n) canonical * (mn, m, n) insertion * _) -> (
      let Eq = eq_of_ins_zero ins in
      check_window_transparency window data_constrs recursive;
      let tyfam = nf_of_neu (force_eval_term tyfam) "check_var_match" in
      let tyfam_args : (D.zero, m, m, dom normal) TubeOf.t =
        match view_type (Lazy.force tyfam.ty) "check_var_match tyfam" with
        | Canonical (_, Pi _, _, tyfam_args) -> (
            match D.compare dim (TubeOf.inst tyfam_args) with
            | Neq -> fatal (Dimension_mismatch ("check_var_match", dim, TubeOf.inst tyfam_args))
            | Eq -> tyfam_args)
        | Canonical (_, UU (_mode, n), ins, tyfam_args) -> (
            let Eq = eq_of_ins_zero ins in
            match D.compare dim n with
            | Neq -> fatal (Dimension_mismatch ("check_var_match", dim, n))
            | Eq -> tyfam_args)
        | _ ->
            let (Locked (_, lctx)) = Ctx.lock ctx window in
            fatal (Show ("tyfam is not a type family", PVal (lctx, Lazy.force tyfam.ty))) in
      (* In our simple version of pattern-matching against a variable, the "indices" and all their boundaries must be distinct free variables with no degeneracies, so that in the branch for each constructor they can be set equal to the computed value of that index for that constructor (and in which they cannot occur).  This is a special case of the unification algorithm described in CDP "Pattern-matching without K" where the only allowed rule is "Solution".  Later we can try to enhance it with their full unification algorithm, at least for non-higher datatypes.  In addition, for a higher-dimensional match, the instantiation arguments must also all be distinct variables, distinct from the indices.  If any of these conditions fail, we raise an exception, catch it, emit a hint, and revert to doing a non-dependent match. *)
      let seen = Hashtbl.create 10 in
      (* An index that is stuck on a metavariable might become a free variable once it is solved, or might not, so we can't tell yet whether the match can refine.  Unless some other index already prevents that, this is an error, rather than falling back to a non-dependent match, since that would make the meaning of the match depend on the order in which metavariables are solved. *)
      let stuck_index = ref None in
      let exception Wont_refine of string * printable option in
      let is_fresh (x : dom normal) =
        (* With glued evaluation, an index can be a glued neutral whose stored value unfolds to a free variable, e.g. a transport along a variable that has been refined to reflexivity.  Such an index refines just as well as a bare variable, so we look through the unfolding. *)
        match view_term x.tm with
        | Neu { head = Live (Var { level; deg; key }); args = Emp; value; ty = _; acted = _ } -> (
            match force_eval value with
            | Unrealized _ ->
                (if Option.is_none (is_id_deg deg) then
                   let (Locked (_, lctx)) = Ctx.lock ctx window in
                   raise_notrace
                     (Wont_refine ("index variable has degeneracy", Some (PNormal (lctx, x)))));
                (* Rebinding a variable rebinds what its *unkeyed* uses evaluate to, so an index variable whose use is keyed cannot be rebound: the value we would bind is available only at the window's modality, not at the variable's own annotation.  Unkeyed means an identity 2-cell on the variable's own annotation, which for an index is the match's window. *)
                (match Modalcell.compare key (Modalcell.id window) with
                | Eq -> ()
                | Neq ->
                    let (Locked (_, lctx)) = Ctx.lock ctx window in
                    raise_notrace
                      (Wont_refine ("index variable is keyed", Some (PNormal (lctx, x)))));
                (if Hashtbl.mem seen level then
                   let (Locked (_, lctx)) = Ctx.lock ctx window in
                   raise_notrace
                     (Wont_refine ("duplicate variable in indices", Some (PNormal (lctx, x)))));
                Hashtbl.add seen level ();
                level
            | _ -> fatal (Anomaly "local variable bound to a potential term"))
        | vx when Option.is_some (blocker_of vx) ->
            if Option.is_none !stuck_index then stuck_index := Some x;
            level
        | _ ->
            let (Locked (_, lctx)) = Ctx.lock ctx window in
            raise_notrace (Wont_refine ("index is not a free variable", Some (PNormal (lctx, x))))
      in
      (* Whether the parameters of the datatype avoid the index variables.  We check this by altering the context to replace all those level variables with unknowns and doing a readback of the pre-indices type family into that context.  If the readback encounters one of the missing level variables, it fails with No_such_level.  But if it encounters them only inside neutrals that are blocked on metavariables, then whether the parameters avoid them depends on how those metavariables are solved, so we return the blockers of those neutrals. *)
      let parameter_blockers () =
        let ctx_noindices = Ctx.forget_levels ctx (Hashtbl.mem seen) in
        let (Locked (_, ctx_noindices)) = Ctx.lock ctx_noindices window in
        let blockers = ref [] in
        with_blocked_dependence
          (fun b -> blockers := b :: !blockers)
          (fun () -> ignore (readback_nf ctx_noindices tyfam));
        !blockers in
      (* Before making these decisions, we retry any postponed constraints that have been woken, in case they solve metavariables in the indices or parameters. *)
      ignore (Global.retry_postponed ());
      match
        try
          (* Check the indices and instantiations, as descibed above. *)
          let index_vars =
            Vec.mmap
              (fun [ tm ] -> CubeOf.mmap { map = (fun _ [ x ] -> is_fresh x) } [ tm ])
              [ var_indices ] in
          let inst_vars = TubeOf.mmap { map = (fun _ [ x ] -> is_fresh x) } [ inst_args ] in
          (match !stuck_index with
          | Some x ->
              let (Locked (_, lctx)) = Ctx.lock ctx window in
              fatal (Undetermined_match_refinement (`Index (PNormal (lctx, x))))
          | None -> ());
          (* Now we also check that none of these free variables occur in the parameters (see parameter_blockers).  This also ensures that they can't appear in the output indices of any of the constructors, since it means the datatype (with parameters but without indices) does not depend on those variables at all.  If they do occur, we emit a hint and fall back to matching against a term.  If they might, depending on the solutions of metavariables, we proceed with a variable match, and below we postpone checking that they don't. *)
          Reporter.try_with ~fatal:(fun d ->
              match d.message with
              | No_such_level _ -> Error ("index variable occurs in parameter", None)
              | _ -> fatal_diagnostic d)
          @@ fun () ->
          let blockers = parameter_blockers () in
          (* If none of that raised any errors, we pass the index check and return the index and instantiation variables. *)
          Ok (index_vars, inst_vars, blockers)
        with Wont_refine (msg, x) -> Error (msg, x)
      with
      | Error (msg, x) ->
          (* If we failed the index check, we emit a hint and proceed to check the match non-dependently. *)
          emit (Code.Matching_wont_refine (msg, x));
          check_nondep_match status ctx (Term.Var index) varty window plus brs None highers motive
            loc
      | Ok (index_vars, inst_vars, blockers) ->
          (* If all of those checks succeed, we continue on the path of a variable match, but if the parameters might involve the indices through unsolved metavariables, we postpone checking that they don't. *)
          (match blockers with
          | [] -> ()
          | blockers ->
              let (Locked (_, lctx)) = Ctx.lock ctx window in
              let attempt () =
                match
                  Reporter.try_with
                    ~fatal:(fun d ->
                      match d.message with
                      | No_such_level _ -> None
                      | _ -> fatal_diagnostic d)
                    (fun () -> Some (parameter_blockers ()))
                with
                | Some [] -> `Done
                | Some blockers -> `Stuck blockers
                | None ->
                    mortal ?loc (Match_parameter_depends_on_index (PNormal (lctx, tyfam)));
                    `Done in
              let report () =
                mortal ?loc (Undetermined_match_refinement (`Parameters (PNormal (lctx, tyfam))))
              in
              Global.postpone ~blockers ~attempt ~report);
          let constr_vars = TubeOf.plus_cube inst_vars (CubeOf.singleton level) in
          (* We start with a preprocesssing step that pairs each user-provided branch with the corresponding constructor information from the datatype. *)
          let user_branches = merge_branches name window brs data_constrs in
          (* We now iterate through the constructors, typechecking the corresponding branches and inserting them in the match tree. *)
          let branches =
            List.fold_left
              (fun branches
                   (constr, (Checkable_branch { xs; body; env; ty } : (dom, a, m) checkable_branch))
                 ->
                (* A branch for a constructor that failed to typecheck fails dependently, whether or not the user supplied it. *)
                if is_failed ty then branches |> Constr.Map.add constr Term.Failed_branch
                else
                  (* Create new level variables for the pattern variables to which the constructor is applied, and add corresponding index variables to the context.  The types of those variables are the domains of the constructor's function-type, evaluated at the closure environment 'env' and the previous new variables (this is what ext_pi does, walking that pi-type).  For a higher-dimensional match, the new variables come with their boundaries in n-dimensional cubes. *)
                  let (Ext_pi
                         { ctx = newctx; values = newvars; normals = newnfs; annotate; comp; out })
                      =
                    ext_pi ctx window env xs (eval_term env ty) in
                  (* Read the indices of the new term that replaces the match variable in the match body off the residual output type, as the values of the type indices at the new pattern variables. *)
                  let index_vals =
                    Vec.map
                      (fun c -> CubeOf.mmap { map = (fun _ [ nf ] -> nf.tm) } [ c ])
                      (indices_of_out "match branch" out dim (Vec.length var_indices)) in
                  (* Assemble a term consisting of the constructor applied to the new variables, along with its boundary, and their types.  To compute their types, we have to extract the datatype applied to its parameters only, pass to boundaries if necessary, and then re-apply it to the new indices. *)
                  let constr_tys = TubeOf.plus_cube tyfam_args (CubeOf.singleton tyfam) in
                  let argtbl = Hashtbl.create 10 in
                  let constr_nfs =
                    CubeOf.mmap
                      {
                        map =
                          (fun fa [ constrty ] ->
                            let k = dom_sface fa in
                            let tm =
                              Value.Constr
                                ( constr,
                                  k,
                                  List.map
                                    (fun (Value.Modal (mu, s)) ->
                                      let (Filter_sface (fb, mu')) = Modality.filter_sface mu fa in
                                      Value.Modal (mu', CubeOf.subcube fb s))
                                    newvars ) in
                            let ty =
                              inst
                                (Vec.fold_left
                                   (fun f a ->
                                     apply_term f
                                       (* Indices cannot have nontrivial modal dependence. *)
                                       (Modality.filter_id (Modality.src window) (dom_sface fa))
                                       (CubeOf.subcube fa a))
                                   constrty.tm index_vals)
                                (TubeOf.build D.zero (D.zero_plus k)
                                   {
                                     build =
                                       (fun fb ->
                                         Hashtbl.find argtbl
                                           (SFace_of (comp_sface fa (sface_of_tface fb))));
                                   }) in
                            let x = { tm; ty = Lazy.from_val ty } in
                            Hashtbl.add argtbl (SFace_of fa) x;
                            x);
                      }
                      [ constr_tys ] in
                  let constr_nf = CubeOf.find_top constr_nfs in
                  (* Since "index_vals" is just a Bwv of Cubes of *values*, we extract the corresponding collection of *normals* from the type.  The main use of this will be to substitute for the index variables, so instead of assembling them into another Bwv of Cubes, we make a hashtable associating those index variables to the corresponding normals.  We also include in the same hashtable the lower-dimensional applications of the same constructor, to be substituted for the instantiation variables. *)
                  match view_type (Lazy.force constr_nf.ty) "check_var_match (inner)" with
                  | Canonical (_, Data { dim = constrdim; indices = Filled indices; _ }, ins, _)
                    -> (
                      let Eq = eq_of_ins_zero ins in
                      match
                        ( D.compare constrdim dim,
                          Fwn.compare (Vec.length var_indices) (Vec.length indices) )
                      with
                      | Neq, _ -> fatal (Anomaly "created datatype has wrong dimension")
                      | _, Neq -> fatal (Anomaly "created datatype has wrong number of indices")
                      | Eq, Eq -> (
                          (* The values being bound live at the domain mode of the window modality. *)
                          let ctxmode = Modality.src window in
                          let new_vals = Hashtbl.create 10 in
                          CubeOf.miter
                            { it = (fun _ [ v; c ] -> Hashtbl.add new_vals v c) }
                            [ constr_vars; constr_nfs ];
                          Vec.miter
                            (fun [ vs; cs ] ->
                              CubeOf.miter
                                { it = (fun _ [ v; c ] -> Hashtbl.add new_vals v c) }
                                [ vs; cs ])
                            [ index_vars; indices ];
                          (* Now we let-bind the match variable to the constructor applied to these new variables, the "index_vars" to the index values, and the inst_vars to the boundary constructor values.  The operation bind_some automatically substitutes these new values into the types and values of other variables in the context, and reorders it if necessary so that each variable only depends on previous ones. *)
                          match Bindsome.bind_some (ctxmode, new_vals) newctx with
                          | None -> fatal (Anomaly "no consistent permutation of context")
                          | Bind_some { checked_perm; oldctx; newctx } -> (
                              (* The type of the match must be specialized in the branches by substituting different constructors for the match variable, as well as the index values for the index variables, and lower-dimensional versions of each constructor for the instantiation variables.  Thus, we readback-eval this type into the new context, to obtain the type at which the branch body will be checked. *)
                              let newty = eval_term (Ctx.env newctx) (readback_val oldctx motive) in
                              (* Now we have to modify the "status" data by readback-eval on the arguments and adding a hypothesized current branch to the match.  *)
                              let status =
                                make_match_status status window plus (Term.Var index) dim `Implicit
                                  branches annotate comp
                                  (Some (oldctx, newctx))
                                  checked_perm constr in
                              (* Finally, we typecheck the "body" of the branch, if the user supplied one. *)
                              match body with
                              | Some body ->
                                  (* We catch and accumulate errors so that later branches can continue to be checked and produce their own errors even if earlier ones fail, recording this branch as failed. *)
                                  Reporter.mortalize ~fallback:(fun () ->
                                      branches |> Constr.Map.add constr Term.Failed_branch)
                                  @@ fun () ->
                                  let branch = check status newctx body newty in
                                  branches
                                  |> Constr.Map.add constr
                                       (Term.Branch
                                          { annotate; comp; perm = checked_perm; tm = branch })
                              (* If not, then we look for something to refute. *)
                              | None -> (
                                  (* First we check whether any of the new pattern variables created by this match belong to an empty datatype and can be refuted.  The pattern variables still have their pre-refinement levels, so we look for the witness in oldctx, just as the motive is read back there; the resulting term is over the same context either way. *)
                                  let result =
                                    match empty_witness oldctx newnfs with
                                    | Ok _ as ok -> ok
                                    | Error _ as err ->
                                        (* Otherwise, we check the stored "refutables", which include all the previous and succeeding pattern variables. *)
                                        let s = ref err in
                                        List.iter
                                          (fun x ->
                                            match !s with
                                            | Ok _ -> ()
                                            | Error errs -> (
                                                let x, window_name = x in
                                                let (Wrap window) =
                                                  refutation_window newctx x window_name in
                                                let (Locked (plus_lock, wctx)) =
                                                  Ctx.lock newctx window in
                                                let stm, sty = synth Kinetic wctx x in
                                                match is_empty sty with
                                                | None -> ()
                                                | Some (Wrap dim) ->
                                                    if refuting_window window then
                                                      s :=
                                                        Ok
                                                          (Term.Match
                                                             {
                                                               window;
                                                               plus_lock;
                                                               tm = stm;
                                                               dim;
                                                               motive = `Nondep;
                                                               branches = Constr.Map.empty;
                                                               display = None;
                                                             })
                                                    else
                                                      s :=
                                                        Error
                                                          (Snoc
                                                             ( errs,
                                                               Nonrefutable_modal_variable window ))
                                                ))
                                          (Option.fold
                                             ~some:(fun r ->
                                               let (Bplus_to bp) = Patternvars.bplus xs in
                                               r.refutables bp)
                                             ~none:[] refutables);
                                        !s in
                                  match result with
                                  (* If we found something to refute, the refuted branch records the empty match that refutes it, which is what evaluating the branch will get stuck on if it is ever reached. *)
                                  | Ok tm ->
                                      branches
                                      |> Constr.Map.add constr
                                           (Term.Branch { annotate; comp; perm = checked_perm; tm })
                                  | Error err ->
                                      Mbwd.miter (fun [ e ] -> emit e) [ err ];
                                      mortal (Missing_constructor_in_match constr);
                                      branches |> Constr.Map.add constr Term.Failed_branch))))
                  | _ -> fatal (Anomaly "created datatype is not a datatype with all its indices"))
              Constr.Map.empty user_branches in
          List.iter
            (fun b ->
              if not !(b.value) then mortal ?loc:b.loc (Zero_dimensional_cube_abstraction "match"))
            highers;
          (* A variable match refines the context in each branch rather than applying a motive, so there is no motive to store, but we record that it is implicitly dependent. *)
          Match
            {
              window;
              plus_lock = plus;
              tm = Term.Var index;
              dim;
              motive = `Implicit;
              branches;
              display = Some (readback_ctx ctx, readback_val ctx motive);
            })
  | _ ->
      let (Locked (_, lctx)) = Ctx.lock ctx window in
      fatal ?loc (Matching_on_nondatatype (PVal (lctx, varty)))

and make_match_status : type dom window mode annotations a am b ab c n x y z.
    (mode, a, potential) status ->
    (dom, window, mode) Modality.t ->
    (a, mode, window, dom, am) plus_lock ->
    (dom, am, kinetic) term ->
    n D.t ->
    (mode, a) Term.match_motive ->
    (mode, a, n) Term.branch Constr.Map.t ->
    (n, mode, annotations, mode, mode, b, mode) VarAnnotate.fwd_t ->
    (mode, b, mode, a, unit, ab) Tctx.bcomp ->
    ((mode, x, z) Ctx.t * (mode, y, z) Ctx.t) option ->
    (c, ab) permute ->
    Constr.t ->
    (mode, c, potential) status =
 fun status window plus_lock newtm dim motive branches annotate comp eval_readback perm constr ->
  let (Potential
         (type hm d any)
         ((head, args, hyp) :
           (hm, d) potential_head
           * (hm, mode, any, live, kinetic) apps
           * ((mode, a, potential) term -> (hm, d, potential) term))) =
    status in
  let head, apps =
    match eval_readback with
    | Some (oldctx, newctx) ->
        (* The head is transformed at the bottom of the spine recursion, where the accumulated locks put the contexts at its mode. *)
        let rec erapps : type m2 any2 x1 z1 k.
            (m2, x1, z1) Ctx.t ->
            (m2, k, z1) env ->
            (hm, m2, any2, live, kinetic) apps ->
            (hm, d) potential_head * (hm, m2, any2, live, kinetic) apps =
         fun oldctx newenv -> function
           | Emp ->
               let (erhead : (hm, d) potential_head) =
                 match head with
                 | Meta (meta, metaenv) ->
                     let (Plus qn) = D.plus (dim_env metaenv) in
                     Meta
                       ( meta,
                         eval_env newenv qn
                           (readback_env oldctx metaenv (Global.find_meta meta).termctx) )
                 | Constant (c, cmode, dim) -> Constant (c, cmode, dim) in
               (erhead, Emp)
           | Snoc (rest, Arg (filter, implicit, xs, ins)) ->
               let modality = Modality.filter_modality filter in
               let (Locked (plus, loldctx)) = Ctx.lock oldctx modality in
               let lnewenv = lock_env newenv plus in
               let erhead, errest = erapps oldctx newenv rest in
               ( erhead,
                 Snoc
                   ( errest,
                     Arg
                       ( filter,
                         implicit,
                         CubeOf.mmap
                           {
                             map =
                               (fun _ [ x ] ->
                                 let tm = eval_term lnewenv (readback_nf loldctx x) in
                                 let ty =
                                   eval_term lnewenv (readback_val loldctx (Lazy.force x.ty)) in
                                 { tm; ty = Lazy.from_val ty });
                           }
                           [ xs ],
                         ins ) ) )
           | Snoc (rest, Field (filter, x, y, z)) ->
               (* The spine inside a modal field projection lives behind a lock by the left adjoint. *)
               let fm = Modality.filter_modality filter in
               let (Locked (plus, loldctx)) = Ctx.lock oldctx fm in
               let lnewenv = lock_env newenv plus in
               let erhead, errest = erapps loldctx lnewenv rest in
               (erhead, Snoc (errest, Field (filter, x, y, z)))
           | Snoc (_, Inst _) -> fatal (Anomaly "inst in make_match_status") in
        erapps oldctx (Ctx.env newctx) args
    | None -> (head, args) in
  let hyp tm =
    let branches = branches |> Constr.Map.add constr (Term.Branch { annotate; comp; perm; tm }) in
    hyp (Term.Match { window; plus_lock; tm = newtm; dim; motive; branches; display = None }) in
  Potential (head, apps, hyp)

(* Refute the first of the supplied terms whose type is an empty datatype, by matching against it with zero branches.  Here "empty" means literally declared as a datatype with no constructors: we don't perform additional matches to expose a term of empty type.  Each term carries its own optional window modality.  If none of them can be refuted, an implicit refutation reports the errors that matching against the first one with zero branches would produce. *)
and check_refute : type mode a b.
    (mode, a, b) Ctx.t ->
    (a synth located * string located list located option) list ->
    [ `Explicit | `Implicit ] ->
    (mode, b, potential) term =
 fun ctx tms i ->
  let rec go err = function
    | [] -> (
        match (i, err) with
        | `Explicit, _ -> fatal Invalid_refutation
        | `Implicit, Some (`Missing constrs) -> missing_constructors constrs
        | `Implicit, Some (`Error err) -> fatal err
        | `Implicit, None -> fatal (Anomaly "no discriminees to refute"))
    | (tm, window_name) :: tms -> (
        let (Wrap window) = refutation_window ctx tm window_name in
        let (Locked (plus_lock, wctx)) = Ctx.lock ctx window in
        let stm, sty = synth Kinetic wctx tm in
        (* The error to report if nothing can be refuted comes from the first term. *)
        let err default = Some (Option.value err ~default) in
        retry_if_stuck sty;
        match view_type sty "check_refute" with
        | Canonical (_, Data { constrs = Emp as constrs; recursive; _ }, ins, _) ->
            check_window_transparency window constrs recursive;
            Term.Match
              {
                window;
                plus_lock;
                tm = stm;
                dim = cod_left_ins ins;
                motive = `Nondep;
                branches = Constr.Map.empty;
                display = None;
              }
        | Canonical (_, Data { constrs = Snoc _ as constrs; _ }, _, _) ->
            go (err (`Missing (Bwd.map (fun (c, _) -> (c, ())) constrs))) tms
        | _ -> go (err (`Error (Code.Matching_on_nondatatype (PVal (wctx, sty))))) tms) in
  go None tms

(* Try empty-matching against each successive domain in an iterated pi-type.  For higher-dimensional pi-types, try empty-matching against each variable in the abstraction cube. *)
and check_empty_match_lam : type mode a b.
    (mode, a, b) Ctx.t ->
    (mode, kinetic) value ->
    [ `First | `Notfirst ] ->
    (mode, b, potential) term =
 fun ctx ty first ->
  match view_type ty "check_empty_match_lam" with
  | Canonical
      (type hmode kn k n)
      (( _,
         Pi
           (type dom domodality dd)
           ({ x = _; filter; implicit; doms; cods } : (dom, domodality, mode, dd, k) pi_args),
         ins,
         tyargs ) :
        (hmode, kinetic) head
        * (mode, k, n) canonical
        * (kn, k, n) insertion
        * (D.zero, kn, kn, mode normal) TubeOf.t) -> (
      let Eq = eq_of_ins_zero ins in
      let modality = Modality.filter_modality filter in
      let outer_dim = BindCube.dim cods in
      let dim = CubeOf.dim doms in
      let newargs, newnfs = dom_vars ctx modality doms in
      let output = tyof_app cods tyargs filter newargs in
      let module S = struct
        type 'c t =
          | Ok : (dom, kinetic) value option * (a, 'c, 'ac) N.plus * dd sface_of option -> 'c t
      end in
      let module Build = NICubeOf.Traverse (S) in
      let (Wrap (names, Ok (firstty, af, fa))) =
        Build.build_left dim
          {
            build =
              (fun fb -> function
                | Ok (firstty, ab, fa) ->
                    let ty = (Binding.value (CubeOf.find newnfs fb)).ty in
                    let firstty = Option.value firstty ~default:(Lazy.force ty) in
                    if Option.is_some (is_empty (Lazy.force ty)) then
                      Fwrap
                        ( NFamOf (`Anon (View.hints_of_ty (Lazy.force ty))),
                          Ok (Some firstty, Suc ab, Some (SFace_of fb)) )
                    else
                      Fwrap
                        ( NFamOf (`Anon (View.hints_of_ty (Lazy.force ty))),
                          Ok (Some firstty, Suc ab, fa) ));
          }
          (Ok (None, Zero, None)) in
      let xs = Variables (D.zero, D.zero_plus dim, names) in
      let newctx =
        Ctx.vis ctx (Modality.filter_idempotent filter) D.zero (D.zero_plus dim) names newnfs af
      in
      (* Locking newctx by the domain's own modality gives a context at the domain mode in which the just-bound variable(s) can be referred to without any explicit key, since the lock exactly matches their own annotating modality; we use this both to check emptiness of the discriminee below and to report errors about the domain type. *)
      let (Locked (plus_lock, wctx)) = Ctx.lock newctx modality in
      match (fa, first) with
      | Some (SFace_of fa), _ ->
          Lam
            ( xs,
              outer_dim,
              filter,
              implicit,
              Match
                {
                  window = modality;
                  plus_lock;
                  tm =
                    Var
                      (Index
                         ( Now,
                           fa,
                           Modality.filter_idempotent filter,
                           plus_with_locks_of_plus_lock plus_lock ));
                  dim;
                  motive = `Nondep;
                  branches = Constr.Map.empty;
                  display = None;
                } )
      | None, `Notfirst ->
          Term.Lam (xs, outer_dim, filter, implicit, check_empty_match_lam newctx output `Notfirst)
      | None, `First ->
          Reporter.try_with
            (fun () ->
              Term.Lam
                (xs, outer_dim, filter, implicit, check_empty_match_lam newctx output `Notfirst))
            ~fatal:(fun d ->
              match d.message with
              | Invalid_refutation -> (
                  let firstty = firstty <|> Anomaly "missing firstty in checking []" in
                  retry_if_stuck firstty;
                  match view_type firstty "is_empty" with
                  | Canonical (_, Data { constrs; _ }, _, _) -> missing_constructors constrs
                  | _ -> fatal (Matching_on_nondatatype (PVal (wctx, firstty))))
              | _ -> fatal_diagnostic d))
  | _ -> fatal Invalid_refutation

(* If a type is an empty datatype, return its dimension. *)
and is_empty : type mode. (mode, kinetic) value -> D.wrapped option =
 fun varty ->
  match view_type varty "is_empty" with
  | Canonical (_, Data { constrs = Emp; _ }, ins, _) -> Some (Wrap (cod_left_ins ins))
  | _ -> None

(* Find the first of a branch's new pattern variables that belongs to an empty datatype and can be refuted -- which is to say, matched against with no branches, since that is what refuting it means.  So this is both the test of whether the branch may be refuted at all and the thing its refutation refutes, which we record in the branch.  In particular, a variable behind a modality that a match could not use as a window does *not* refute the branch: eliminating such a variable is exactly what that modality forbids, and accepting it would admit a definition that is not total but gets stuck on the constructor in question.  The return value is either the empty match that refutes that variable, or an optional code that might warn the user about a variable they expected to refute not having a sufficiently transparent window. *)
and empty_witness : type mode n a c.
    (mode, a, c) Ctx.t ->
    ?errors:Reporter.Code.t Bwd.t ->
    (n, mode) modal_binding_cube list ->
    ((mode, c, potential) term, Reporter.Code.t Bwd.t) Result.t =
 fun ctx ?(errors = Emp) -> function
  | [] -> Error errors
  | Modal (modality, nfs) :: nfss -> (
      match empty_witness_cube ctx modality nfs with
      | Error e -> empty_witness ctx ~errors:(Bwd.append errors e) nfss
      | Ok _ as r -> r)

and empty_witness_cube : type mode dom modality k n a c.
    (mode, a, c) Ctx.t ->
    (dom, modality, mode, k, n) Modality.filter_dim ->
    (k, dom Binding.t) CubeOf.t ->
    ((mode, c, potential) term, Reporter.Code.t list) Result.t =
 fun ctx modality nfs ->
  (* First we check whether there are any empty types.  If not, there is no need to inspect the modality at all, and no hint message to report if the modality is not usable.  Note that all the terms have the same modality, so there's never any need to go past the first term with an empty type. *)
  let s = ref None in
  CubeOf.miter
    {
      it =
        (fun _ [ x ] ->
          match !s with
          | Some _ -> ()
          | None -> (
              let nf = Binding.value x in
              match is_empty (Lazy.force nf.ty) with
              | None -> ()
              | Some dim -> s := Some (nf, dim)));
    }
    [ nfs ];
  match !s with
  | None -> Error []
  | Some (nf, Wrap dim) ->
      let mu = Modality.filter_modality modality in
      (* Refuting a variable is matching against it with no branches, so its modality must be one a match could use as a window. *)
      if not (refuting_window mu) then Error [ Nonrefutable_modal_variable mu ]
      else
        (* The variable is annotated by mu, so it is nameable in the context locked by mu, which is exactly the context a match through mu as its window reads its discriminee in. *)
        let (Locked (plus_lock, lctx)) = Ctx.lock ctx mu in
        Ok
          (Term.Match
             {
               window = mu;
               plus_lock;
               tm = readback_val lctx nf.tm;
               dim;
               motive = `Nondep;
               branches = Constr.Map.empty;
               display = None;
             })

and check_data : type mode a b i.
    recursive:Positivity.recursion ->
    hints:hints ->
    tyfam:(mode, b, kinetic) term ->
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    (mode, kinetic) value ->
    i Fwn.t ->
    (Constr.t, (mode, b, kinetic) term) Abwd.t ->
    (Constr.t * a Raw.dataconstr located) list ->
    (mode, b, potential) term =
 fun ~recursive ~hints ~tyfam status ctx ty num_indices checked_constrs raw_constrs ->
  match (raw_constrs, status) with
  | [], Potential _ ->
      Canonical
        (Data
           {
             indices = num_indices;
             (* Typechecking a datatype declaration produces one of evaluation dimension zero. *)
             evaldim = D.zero;
             constrs = checked_constrs;
             recursive;
             hints;
             tyfam;
           })
  | ( (c, { value = Dataconstr (args, output); loc }) :: raw_constrs,
      Potential (head, current_apps, hyp) ) -> (
      with_loc loc @@ fun () ->
      (* Temporarily bind the current constant to the up-until-now value, for recursive purposes, and also for specifying the output types for indexed inductive families (and presumably, one day, for higher inductive types). *)
      run_with_definition head
        (hyp
           (Term.Canonical
              (Data
                 {
                   indices = num_indices;
                   evaldim = D.zero;
                   constrs = checked_constrs;
                   recursive = `Recursive;
                   hints;
                   tyfam;
                 })))
      @@ fun () ->
      match (Abwd.find_opt c checked_constrs, output) with
      | Some _, _ ->
          (* A duplicate constructor doesn't prevent us from going on with the first one of that name. *)
          mortal (Duplicate_constructor_in_data c);
          check_data ~recursive ~hints ~tyfam status ctx ty num_indices checked_constrs raw_constrs
      | None, Some output ->
          let crec, (checked_constrs : (Constr.t, (mode, b, kinetic) term) Abwd.t) =
            Reporter.mortalize ~fallback:(fun () ->
                (`Recursive, checked_constrs |> Abwd.add c (Term.Failed Kinetic)))
            @@ fun () ->
            (* If some of the argument types fail, we go on to check the others and the output type, and then the constructor fails. *)
            let Checked_tel (args, newctx), crec =
              Positivity.scope @@ fun () -> check_tel ctx args in
            (* Note the type of each field is checked *kinetically*: it's not part of the case tree. *)
            let coutput = check Kinetic newctx output (universe (Ctx.mode ctx) D.zero) in
            if Telescope.has_failed args then fatal (Dependent "failed constructor argument");
            let err = Code.Invalid_constructor_type (c, Left "head must be current datatype") in
            match eval_term (Ctx.env newctx) coutput with
            | Neu
                {
                  head = Live (Const { name = out_head; ins });
                  args = out_apps;
                  value = _;
                  ty = _;
                  acted = _;
                } -> (
                match head with
                | Constant (cc, _, n) when cc = out_head && Option.is_some (is_id_ins ins) -> (
                    match D.compare_zero n with
                    | Pos _ ->
                        fatal ?loc:output.loc
                          (Unimplemented "indexed inductive types nested inside higher comatches")
                    | Zero -> (
                        (* We re-extract the indices only to validate that the output is the current datatype applied to the correct parameters and the right number of indices; the index values themselves are recovered on demand from the stored output. *)
                        let (Wrap indices) = get_indices newctx c current_apps out_apps output.loc in
                        match Fwn.compare (Vec.length indices) num_indices with
                        | Eq -> (crec, checked_constrs |> Abwd.add c (Telescope.pis args coutput))
                        | _ ->
                            (* This can happen if the number of indices expected, which is computed from the type the datatype is being checked against, differs from the number of arguments the current constant actually takes.  For instance, if a 'match' with an explicit motive is used to define an indexed family, the motive could specify fewer indices than the constant has. *)
                            fatal ?loc:output.loc
                              (Invalid_constructor_type (c, Left "wrong number of index arguments"))
                        ))
                | _ -> fatal ?loc:output.loc err)
            | _ -> fatal ?loc:output.loc err in
          check_data ~recursive:(Positivity.merge recursive crec) ~hints ~tyfam status ctx ty
            num_indices checked_constrs raw_constrs
      | None, None -> (
          (* If the output wasn't supplied, there can't be any indices. *)
          match num_indices with
          | Zero ->
              let crec, (checked_constrs : (Constr.t, (mode, b, kinetic) term) Abwd.t) =
                Reporter.mortalize ~fallback:(fun () ->
                    (`Recursive, checked_constrs |> Abwd.add c (Term.Failed Kinetic)))
                @@ fun () ->
                let Checked_tel (args, newctx), crec =
                  Positivity.scope @@ fun () -> check_tel ctx args in
                if Telescope.has_failed args then fatal (Dependent "failed constructor argument");
                (* In this case, the output of the constructor is the datatype itself. *)
                let output =
                  readback_neu ~canonical:`Canonical newctx (head_of_potential head) current_apps
                in
                (crec, checked_constrs |> Abwd.add c (Telescope.pis args output)) in
              check_data ~recursive:(Positivity.merge recursive crec) ~hints ~tyfam status ctx ty
                Fwn.zero checked_constrs raw_constrs
          | Suc _ ->
              mortal (Missing_constructor_type c);
              check_data ~recursive:`Recursive ~hints ~tyfam status ctx ty num_indices
                (checked_constrs |> Abwd.add c (Term.Failed Kinetic))
                raw_constrs))

and get_indices : type mode hmode1 hmode2 a b any1 any2.
    (mode, a, b) Ctx.t ->
    Constr.t ->
    (hmode1, mode, any1, live, kinetic) apps ->
    (hmode2, mode, any2, live, kinetic) apps ->
    Asai.Range.t option ->
    (mode, b, kinetic) term Vec.wrapped =
 fun ctx c current output loc ->
  with_loc loc @@ fun () ->
  let (Split_apps (output_params, output_indices)) =
    split_apps_at_length current output
    <|> Invalid_constructor_type (c, Left "wrong number of index arguments") in
  (* We walk the remaining forward sequence of applications, which must consist of ordinary Args at the ambient mode: Fields (in particular modal ones) cannot be indices.  The mode equation between the start of the remainder and the ambient mode only becomes available once we reach the end of the sequence, so we return it from the recursion. *)
  let rec go : type m1. (m1, mode) Fwd_app.fwd -> (m1, mode) Eq.t * (mode, b, kinetic) term list =
    function
    | Nil -> (Eq, [])
    | Cons
        ( Arg
            (type dom modality n k m mk)
            ((filter, _, arg, ins) :
              (dom, modality, m1, n, m) Modality.filter_dim
              * implicitness
              * (n, dom normal) CubeOf.t
              * (mk, m, k) insertion),
          rest ) -> (
        let Eq, tms = go rest in
        let modality = Modality.filter_modality filter in
        match (is_id_ins ins, Modality.compare_id modality, D.compare (CubeOf.dim arg) D.zero) with
        | Some _, Eq, Eq ->
            (Eq, (readback_nf ctx (CubeOf.find_top arg) : (mode, b, kinetic) term) :: tms)
        | None, _, _ -> fatal (Invalid_constructor_type (c, Left "no degeneracies are allowed"))
        | _, Neq, _ ->
            fatal (Invalid_constructor_type (c, Left "no modal applications are allowed"))
        | _, _, Neq ->
            fatal (Invalid_constructor_type (c, Left "applications must be zero-dimensional")))
    | Cons (Field _, _) -> fatal (Anomaly "field is not an index") in
  let Eq, tms = go output_indices in
  match equal_apps ctx current output_params with
  | None -> fatal (Invalid_constructor_type (c, Left "unequal parameters"))
  | Some (Error (Unequal why | Stuck (why, _))) -> fatal (Invalid_constructor_type (c, Right why))
  | Some (Ok ()) -> Vec.of_list tms

(* The common prefix of checking a codatatype or record type, which returns a (cube of) variables belonging to the up-until-now type so that later fields can refer to earlier ones.  It also dynamically binds the current constant or metavariable, if possible, to that value for recursive purposes.  Since this binding has to scope over the rest of the functions that are specific to codata or records, it uses CPS. *)
and with_codata_so_far : type mode a b n c et.
    (mode, b, potential) status ->
    (potential, et) eta ->
    (mode, a, b) Ctx.t ->
    opacity ->
    hints ->
    n D.t ->
    (D.zero, n, n, mode normal) TubeOf.t ->
    (mode * b * D.zero * n * et) Term.CodatafieldAbwd.t ->
    (mode, n, n, b, et) Fibrancy.Codata.t ->
    ((mode, n) self_vars -> (mode, b, potential) term -> c) ->
    c =
 fun (Potential (h, args, hyp)) eta ctx opacity hints dim tyargs checked_fields (Fibrancy fibrancy)
     cont ->
  let mode = Ctx.mode ctx in
  let domvars =
    (* We can always create a constant with the (0,0,0) insertion, even if its dimension is actually higher. *)
    let head = Live (head_of_potential h) in
    let fibrancy_fields = Fibrancy.Codata.finish mode checked_fields fibrancy in
    (* The types of the self variable and its boundary: the codatatype-so-far and the boundary of the type being checked against. *)
    let selftys () =
      let value = eval_codata (Ctx.env ctx) eta opacity hints dim checked_fields fibrancy_fields in
      let prev_ety =
        Neu
          {
            head;
            args;
            value = ready value;
            ty = lazy (inst (universe mode dim) tyargs);
            acted = [];
          } in
      TubeOf.plus_cube
        (TubeOf.mmap { map = (fun _ [ nf ] -> nf.tm) } [ tyargs ])
        (CubeOf.singleton prev_ety) in
    (* The self variable, annotated by the left adjoint f of a specified adjunction, in the context locked by the right adjoint g (which is where it will be added).  Only the level of that context matters to dom_vars, and locking doesn't change that.  But the *type* of such a variable lives in the context locked by g and then by f, whereas the codatatype-so-far lives in the unlocked context; we transport it there along the adjunction unit 1 ⇒ gf, which is exactly the substitution that MTT associates to that 2-cell.  For an ordinary field the unit is an identity cell and this is a no-op. *)
    let domvars : type f g gmode.
        (mode, f, g, gmode) Modalcell.adjunction -> (n, mode Ctx.Binding.t) CubeOf.t =
     fun adj ->
      let (Locked (_, lctx)) = Ctx.lock ctx (Modalcell.adj_right adj) in
      let (Adjunction { unit; _ }) = adj in
      let tys =
        CubeOf.mmap { map = (fun _ [ ty ] -> act_value ty (id_deg D.zero) unit) } [ selftys () ]
      in
      snd (dom_vars lctx (Modalcell.adj_left adj) tys) in
    Self_vars { self = domvars } in
  let codataterm =
    Term.Canonical
      (Codata
         {
           eta;
           opacity;
           hints;
           (* Typechecking a codatatype declaration produces one of evaluation dimension zero: its self variable has just the intrinsic dimension, and each higher field has just its declared type. *)
           evaldim = D.zero;
           dim;
           plusdim = D.zero_plus dim;
           fields = checked_fields;
           fibrancy = Some fibrancy;
           is_glue = None;
         }) in
  run_with_definition h (hyp codataterm) @@ fun () -> cont domvars codataterm

and check_codata : type mode a b n et.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    opacity ->
    (potential, et) eta ->
    hints ->
    (D.zero, n, n, mode normal) TubeOf.t ->
    (mode * b * D.zero * n * et) Term.CodatafieldAbwd.t ->
    (mode, n, n, b, et) Fibrancy.Codata.t ->
    (Field.wrapped * a Raw.codatafield) list ->
    (mode, b, potential) term =
 fun status ctx opacity eta hints tyargs checked_fields fibrancy raw_fields ->
  let dim = TubeOf.inst tyargs in
  match raw_fields with
  | [] ->
      with_codata_so_far status eta ctx opacity hints dim tyargs checked_fields fibrancy
      @@ fun _ codataterm -> codataterm
  | (Wrap fld, Codatafield (x, lock, self_ty, rty)) :: raw_fields -> (
      with_codata_so_far status eta ctx opacity hints dim tyargs checked_fields fibrancy
      @@ fun (Self_vars { self }) _ ->
      (* If a type was given for the self variable, it must be equal to the current codatatype with its parameters. *)
      (match self_ty with
      | Some self_ty -> (
          let cself_ty = check Kinetic ctx self_ty (universe (Ctx.mode ctx) D.zero) in
          let eself_ty = eval_term (Ctx.env ctx) cself_ty in
          let err : Code.t =
            Invalid_self_variable_type (fld, Left ("head must be current " ^ record_or_codata eta))
          in
          with_loc self_ty.loc @@ fun () ->
          match (eself_ty, status) with
          | ( Neu { head = Live (Const { name; ins = _ }); args; value = _; ty = _; acted = _ },
              Potential (Constant (pname, _, _), pargs, _) ) ->
              if name = pname then
                match equal_apps ctx args pargs with
                | None -> fatal (Invalid_self_variable_type (fld, Left "unequal parameters"))
                | Some (Error (Unequal why | Stuck (why, _))) ->
                    fatal (Invalid_self_variable_type (fld, Right why))
                | Some (Ok ()) -> ()
              else fatal err
          | _ -> fatal err)
      | None -> ());
      (* A lower field and a higher field can't share a name, since projections at that name would be ambiguous.  If they do, we report it and omit the later field, since there is already a field by that name. *)
      let name_clash () =
        match CodatafieldAbwd.find_string_opt checked_fields (Field.to_string fld) with
        | Some (CodatafieldAbwd.Entry (fld', _)) -> (
            match (D.compare_zero (Field.dim fld), D.compare_zero (Field.dim fld')) with
            | Zero, Pos _ | Pos _, Zero ->
                mortal (Lower_and_higher_methods_in_codata (Field.to_string fld));
                true
            | _ -> false)
        | None -> false in
      (* A modal field is specified by giving the left adjoint of its adjunction as a locking annotation on the self variable; we ask the mode theory whether that modality is sinister to obtain the adjunction data.  An unannotated field is modal over the identity adjunction. *)
      let get_adjunction () : mode Modalcell.any_adjunction =
        match lock with
        | None -> Any_adjunction (Modalcell.id_adjunction (Ctx.mode ctx))
        | Some lockname -> (
            match Modality.of_name_src lockname.value (Ctx.mode ctx) with
            | Error e -> modality_fatal "field locking annotation" (e :> modality_error)
            | Ok (Wrap f) -> (
                match Modalcell.sinister f with
                | Some (Sinister adj) -> Any_adjunction adj
                | None -> fatal (Modality_not_sinister f))) in
      match (D.compare_zero (Field.dim fld), D.compare_zero (TubeOf.inst tyargs), eta) with
      | Zero, _, _ ->
          (* Zero-dimensional field *)
          (* If the field fails to typecheck, we record its type as Failed. *)
          let failed : type f g gmode ag.
              (mode, f, g, gmode) Modalcell.adjunction ->
              (b, mode, g, gmode, ag) plus_lock ->
              (mode * b * D.zero * n * et) Term.CodatafieldAbwd.t
              * (mode, n, n, b, et) Fibrancy.Codata.t =
           fun adj plus_lock ->
            let entry =
              CodatafieldAbwd.Entry
                (fld, Codatafield (x, adj, plus_lock, Lower (Term.Failed Kinetic))) in
            (Snoc (checked_fields, entry), Fibrancy.Codata.add_field (Ctx.mode ctx) fibrancy entry)
          in
          let checked_fields, fibrancy =
            if name_clash () then (checked_fields, fibrancy)
            else
              match
                Reporter.mortalize ~fallback:(fun () -> None) (fun () -> Some (get_adjunction ()))
              with
              (* If we couldn't even find the adjunction of the field, we use the identity one to make it as failed. *)
              | None ->
                  failed (Modalcell.id_adjunction (Ctx.mode ctx)) (plus_no_lock (Ctx.mode ctx))
              | Some (Any_adjunction adj) -> (
                  let (Adjunction { left; right; _ }) = adj in
                  (* The type of a modal field is checked in a context locked by the right adjoint and then extended by the self variable, which is annotated by the left adjoint. *)
                  let (Locked (plus_lock, lctx)) = Ctx.lock ctx right in
                  Reporter.mortalize ~fallback:(fun () -> failed adj plus_lock) @@ fun () ->
                  (* Since the self variable is annotated by the left adjoint, its dimensions are filtered by it; but the self variable has the dimension of the codatatype, so for now we require that dimension to be unfiltered.  (A nonparametric modal field of a zero-dimensional codatatype is fine: it is at higher *substitution* dimensions that such a field disappears, which is handled elsewhere.) *)
                  let (Has_filter left_filter) = Modality.filter left dim in
                  match Modality.filter_is_trivial dim left_filter with
                  | None ->
                      fatal
                        (Unimplemented
                           "nonparametric modal fields of higher-dimensional codatatypes")
                  | Some Eq ->
                      let newctx =
                        Ctx.cube_vis lctx (Modality.filter_idempotent left_filter) x (self adj)
                      in
                      (* Note the type of each field is checked *kinetically*: it's not part of the case tree. *)
                      let cty = check Kinetic newctx rty (universe (Modality.src right) D.zero) in
                      let entry =
                        CodatafieldAbwd.Entry (fld, Codatafield (x, adj, plus_lock, Lower cty))
                      in
                      ( Snoc (checked_fields, entry),
                        Fibrancy.Codata.add_field (Ctx.mode ctx) fibrancy entry )) in
          check_codata status ctx opacity eta hints tyargs checked_fields fibrancy raw_fields
      | Pos _, Zero, Noeta ->
          (* Higher-dimensional field, currently requires a zero-dimensional codatatype (non-Gel). *)
          (* If the field fails to typecheck, we record its type as Failed. *)
          let failed : type f g gmode.
              (mode, f, g, gmode) Modalcell.adjunction ->
              (mode * b * D.zero * n * et) Term.CodatafieldAbwd.t =
           fun adj ->
            let (Adjunction { left; right; _ }) = adj in
            let (Locked (plus_lock, lctx)) = Ctx.lock ctx right in
            let newctx = Ctx.cube_vis lctx (Modality.filter_zero left) x (self adj) in
            let (Degctx (plusmap, _, _)) = degctx newctx (Field.dim fld) in
            let fldty = singleton_fieldtype (Field.dim fld) plusmap (Term.Failed Kinetic) in
            Snoc
              ( checked_fields,
                CodatafieldAbwd.Entry
                  (fld, Codatafield (x, adj, plus_lock, Higher (readback_ctx lctx, fldty))) ) in
          let checked_fields =
            if name_clash () then checked_fields
            else
              match
                Reporter.mortalize ~fallback:(fun () -> None) (fun () -> Some (get_adjunction ()))
              with
              (* If we couldn't even find the adjunction of the field, we use the identity one to mark it as failed. *)
              | None -> failed (Modalcell.id_adjunction (Ctx.mode ctx))
              | Some (Any_adjunction adj) -> (
                  Reporter.mortalize ~fallback:(fun () -> failed adj) @@ fun () ->
                  let (Adjunction { left; right; _ }) = adj in
                  let i = Field.dim fld in
                  (* We currently only support fully parametric modalities on higher fields, so that the field's modality filters none of its intrinsic dimensions.  This keeps the interaction of the modal keying with the higher-dimensional degeneracies trivial. *)
                  let (Has_filter left_filter) = Modality.filter left i in
                  let (Has_filter right_filter) = Modality.filter right i in
                  match
                    ( Modality.filter_is_trivial i left_filter,
                      Modality.filter_is_trivial i right_filter )
                  with
                  | None, _ | _, None -> fatal (Unimplemented "nonparametric modal higher fields")
                  | Some Eq, Some Eq ->
                      (* Exactly as for a lower field, we lock the context by the right adjoint and extend it by the self variable, annotated by the left adjoint (whose type "self" transports there along the adjunction unit).  We save the readback of the *locked* context, since checking this field at a nontrivial partial bijection requires eval-readbacking the field type's closure environment, which lives over it: the self variable is supplied to the field type after that degeneration rather than carried through it. *)
                      let (Locked (plus_lock, lctx)) = Ctx.lock ctx right in
                      let newctx = Ctx.cube_vis lctx (Modality.filter_zero left) x (self adj) in
                      let fldtermctx = readback_ctx lctx in
                      (* Only then do we degenerate the whole thing by the field's intrinsic dimension, which makes the self variable into an i-dimensional cube along with the rest of the context. *)
                      let (Degctx (plusmap, degctx, _)) = degctx newctx i in
                      let cty = check Kinetic degctx rty (universe (Modality.src right) D.zero) in
                      (* Since the codatatype has evaluation dimension zero, that declared type is the field's only instance. *)
                      let entry =
                        CodatafieldAbwd.Entry
                          ( fld,
                            Codatafield
                              ( x,
                                adj,
                                plus_lock,
                                Higher (fldtermctx, singleton_fieldtype i plusmap cty) ) ) in
                      Snoc (checked_fields, entry)) in
          check_codata status ctx opacity eta hints tyargs checked_fields fibrancy raw_fields
      | Pos _, Zero, Eta -> fatal (Unimplemented "higher fields in record types")
      | Pos _, Pos _, _ -> fatal (Unimplemented "higher fields in higher-dimensional codatatypes"))

and check_record : type mode a f1 f2 f af d acd b n.
    (mode, b, potential) status ->
    n D.t ->
    (mode, a, b) Ctx.t ->
    opacity ->
    hints ->
    (D.zero, n, n, mode normal) TubeOf.t ->
    (N.zero, n, binder_name, f1) NICubeOf.t ->
    (D.zero Field.t * string * unit, f2) Bwv.t ->
    (f1, f2, f) N.plus ->
    (a, f, af) N.plus ->
    (mode * b * D.zero * n * has_eta) Term.CodatafieldAbwd.t ->
    (mode, n, n, b, has_eta) Fibrancy.Codata.t ->
    (* The checked type of the previous field, if it typechecked, for a next field that shares it. *)
    (mode, (b, (mode id, n) dim_entry) snoc, kinetic) term option ->
    (af, d, acd) Raw.tel ->
    (mode, b, potential) term =
 fun status dim ctx opacity hints tyargs vars ctx_fields fplus af checked_fields fibrancy prev
     raw_fields ->
  match raw_fields with
  | Emp ->
      let fields, Fibrancy fibrancy = (checked_fields, fibrancy) in
      Term.Canonical
        (Codata
           {
             eta = Eta;
             opacity;
             hints;
             evaldim = D.zero;
             dim;
             plusdim = D.zero_plus dim;
             fields;
             fibrancy = Some fibrancy;
             is_glue = None;
           })
  | Ext (None, _, _, _, _) | Same (None, _) -> fatal (Anomaly "unnamed field in check_record")
  | Ext (Some name, _, modality, rty, raw_fields) ->
      check_record_field status dim ctx opacity hints tyargs vars ctx_fields fplus af checked_fields
        fibrancy name
        (fun newctx ->
          match Modality.of_name_tgt (Ctx.mode ctx) modality.value with
          | Error e -> modality_fatal "field annotation" (e :> modality_error)
          | Ok (Wrap modality) -> (
              match Modality.compare_id modality with
              | Neq -> fatal (Unimplemented "modal record fields in telescope syntax")
              | Eq -> check Kinetic newctx rty (universe (Ctx.mode ctx) D.zero)))
        raw_fields
  (* A field sharing the type of the previous one, such as snd in "sig (fst snd : A)".  The field variables are projections of the self variable, so all the fields are checked in the same context, and we can reuse the checked type of the previous field.  If that failed to typecheck, it is Failed, its error has already been reported, and this field is Failed too. *)
  | Same (Some name, raw_fields) ->
      check_record_field status dim ctx opacity hints tyargs vars ctx_fields fplus af checked_fields
        fibrancy name
        (fun _ -> prev <|> Anomaly "shared type at the start of a record")
        raw_fields

(* Add one field to a record type, whose type is computed from the context in which it is checked. *)
and check_record_field : type mode a f1 f2 f af d acd b n.
    (mode, b, potential) status ->
    n D.t ->
    (mode, a, b) Ctx.t ->
    opacity ->
    hints ->
    (D.zero, n, n, mode normal) TubeOf.t ->
    (N.zero, n, binder_name, f1) NICubeOf.t ->
    (D.zero Field.t * string * unit, f2) Bwv.t ->
    (f1, f2, f) N.plus ->
    (a, f, af) N.plus ->
    (mode * b * D.zero * n * has_eta) Term.CodatafieldAbwd.t ->
    (mode, n, n, b, has_eta) Fibrancy.Codata.t ->
    string ->
    ((mode, af, (b, (mode id, n) dim_entry) snoc) Ctx.t ->
    (mode, (b, (mode id, n) dim_entry) snoc, kinetic) term) ->
    (af N.suc, d, acd) Raw.tel ->
    (mode, b, potential) term =
 fun status dim ctx opacity hints tyargs vars ctx_fields fplus af checked_fields fibrancy name
     field_ty raw_fields ->
  with_codata_so_far status Eta ctx opacity hints dim tyargs checked_fields fibrancy
  @@ fun (Self_vars { self }) _ ->
  let fld = Field.intern name D.zero in
  let add_field cty =
    let entry =
      CodatafieldAbwd.Entry
        ( fld,
          Codatafield
            (None, Modalcell.id_adjunction (Ctx.mode ctx), plus_no_lock (Ctx.mode ctx), Lower cty)
        ) in
    (cty, Bwd.Snoc (checked_fields, entry), Fibrancy.Codata.add_field (Ctx.mode ctx) fibrancy entry)
  in
  let cty, checked_fields, fibrancy =
    (* If the field fails to typecheck, we record its type as Failed. *)
    Reporter.mortalize ~fallback:(fun () -> add_field (Term.Failed Kinetic)) @@ fun () ->
    let selfvars = self (Modalcell.id_adjunction (Ctx.mode ctx)) in
    let newctx = Ctx.vis_fields ctx vars selfvars ctx_fields fplus af in
    add_field (field_ty newctx) in
  check_record status dim ctx opacity hints tyargs vars
    (Bwv.Snoc (ctx_fields, (fld, name, ())))
    (Suc fplus) (Suc af) checked_fields fibrancy (Some cty) raw_fields

and check_struct : type mode a b c s m n mn et.
    (mode, b, s) status ->
    (s, et) eta ->
    (mode, a, b) Ctx.t ->
    (* The type we are checking against *)
    (mode, kinetic) value ->
    (* m is the dimension to which that type has been substituted, and n is the Gel dimension of that type. *)
    m D.t ->
    (m, n, mn) D.plus ->
    (mode, m, n, c, et) codata_args ->
    (D.zero, mn, mn, mode normal) TubeOf.t ->
    (* The fields supplied by the user *)
    ((string * string list) option, [ `Normal | `Cube ] located * a check located) Abwd.t ->
    (mode, b, s) term =
 fun status eta ctx ty m mn ({ fields; _ } as codata_args) tyargs tms ->
  (* If a field fails to typecheck, it is recorded as Failed, so that we can go on to check later fields: those that depend on the failed one will then fail dependently. *)
  (* The type of each record field, at which we check the corresponding field supplied in the struct, is the type associated to that field name in general, evaluated at the supplied parameters and at "the term itself".  We don't have the whole term available while typechecking, of course, but we can build a version of it that contains all the previously typechecked fields, which is all we need for a well-typed record.  So we iterate through the fields (in the order specified in the *type*, since that determines the dependencies) while also accumulating the previously typechecked and evaluated fields.  At the end, we throw away the evaluated fields (although as usual, that seems wasteful).  Note that check_fields returns a modified version of the *user* fields 'tms', since it may need to resolve positional fields to named ones. *)
  let tms, ctms =
    check_fields status eta ctx ty m mn codata_args
      (* We convert the backwards alist of fields and types into a forwards list, for forwards recursion.  This should contain each field name only once, even for higher fields, since it comes from the codatatype where all the instances of a higher field are grouped into a pbijmap. *)
      (Bwd.to_list fields)
      tyargs
      (Abwd.map (fun (cube, { value; loc }) -> (cube, { value = Some value; loc })) tms)
      Emp Emp in
  (* We had to typecheck the fields in the order given in the record type, since later ones might depend on earlier ones.  But then we re-order them back to the order given in the struct, to match what the user wrote. *)
  let fields =
    Bwd.fold_left
      (fun fields -> function
        (* If the term is still there, or if there are any remaining unlabeled fields, they are extra. *)
        | Some fldins, (_, { value = Some _; loc = tmloc }) ->
            mortal ?loc:tmloc (extra_field_in_struct eta fldins);
            fields
        | None, (_, tm) ->
            mortal ?loc:tm.loc (Extra_field_in_tuple None);
            fields
        | Some (fld, _), (_, { value = None; loc = tmloc }) -> (
            (* In the case of higher fields, the same field name will appear more than once in tms, but it will appear only once in the returned ctms; thus we take it only if it hasn't already been taken. *)
            match
              ( Term.StructfieldAbwd.find_string_opt fields fld,
                Term.StructfieldAbwd.find_string_opt ctms fld )
            with
            | Some _, _ -> fields
            | None, Some x -> Snoc (fields, x)
            | None, None ->
                fatal ?loc:tmloc (Anomaly "taken raw field didn't end up in checked fields")))
      Emp tms in
  Term.Struct { eta; dim = m; fields; energy = energy status }

and check_fields : type mode a b c s m n mn et.
    (mode, b, s) status ->
    (s, et) eta ->
    (mode, a, b) Ctx.t ->
    (* As before, the type, its substitution dimension, its Gel dimension, and its arguments *)
    (mode, kinetic) value ->
    m D.t ->
    (m, n, mn) D.plus ->
    (mode, m, n, c, et) codata_args ->
    (* The fields from the codatatype, to be checked against *)
    (mode * c * D.zero * n * et) Term.CodatafieldAbwd.entry list ->
    (D.zero, mn, mn, mode normal) TubeOf.t ->
    (* The fields supplied by the user *)
    ((string * string list) option, [ `Normal | `Cube ] located * a check option located) Abwd.t ->
    (* The fields we have checked so far *)
    (mode * (m * b * s * et)) Term.StructfieldAbwd.t ->
    (* Evaluated versions of the fields we have checked so far *)
    (mode * m * s * et) Value.StructfieldAbwd.t ->
    ((string * string list) option, [ `Normal | `Cube ] located * a check option located) Abwd.t
    * (mode * (m * b * s * et)) Term.StructfieldAbwd.t =
 fun status eta ctx ty m mn codata_args fields tyargs tms ctms etms ->
  (* Build a temporary value-struct consisting of the so-far checked and evaluated fields.  The insertion on a struct being checked is the identity, but it stores the substitution dimension of the type being checked against.  If this is a higher-dimensional record (e.g. Gel), there could be a nontrivial right dimension being trivially inserted, but that will get added automatically by an appropriate symmetry action if it happens. *)
  let str = Value.Struct { fields = etms; ins = ins_zero m; energy = energy status; eta } in
  match (fields, status) with
  | [], _ -> (tms, ctms)
  | Entry (fld, cdf) :: fields, Potential (name, args, hyp) ->
      (* Temporarily bind the current constant to the up-until-now value, for (co)recursive purposes.  Any fields that failed are bound to Failed, so later fields can be typechecked unless they depend on those particular ones. *)
      run_with_definition name
        (hyp (Term.Struct { eta; dim = m; fields = ctms; energy = energy status }))
      @@ fun () ->
      (* The insertion on the *constant* being checked, by contrast, is always zero, since the constant is not nontrivially substituted at all yet. *)
      let head = Live (head_of_potential name) in
      let prev_etm =
        Neu { head; args; value = ready (Val str); ty = Lazy.from_val ty; acted = [] } in
      check_field status eta ctx ty m mn codata_args fields tyargs fld cdf prev_etm tms ctms etms
  | Entry (fld, cdf) :: fields, Kinetic ->
      let prev_etm = str in
      check_field status eta ctx ty m mn codata_args fields tyargs fld cdf prev_etm tms ctms etms

and check_field : type mode a b c s m n mn i et.
    (mode, b, s) status ->
    (s, et) eta ->
    (mode, a, b) Ctx.t ->
    (* As before, the type, its dimensions, and its arguments *)
    (mode, kinetic) value ->
    m D.t ->
    (m, n, mn) D.plus ->
    (mode, m, n, c, et) codata_args ->
    (mode * c * D.zero * n * et) Term.CodatafieldAbwd.entry list ->
    (D.zero, mn, mn, mode normal) TubeOf.t ->
    (* The field being checked, by name and by data from the codatatype *)
    i Field.t ->
    (i, mode * c * D.zero * n * et) Term.Codatafield.t ->
    (* The up-until-now term being checked *)
    (mode, kinetic) value ->
    (* As before, user terms, checked terms, value terms, and errors *)
    ((string * string list) option, [ `Normal | `Cube ] located * a check option located) Abwd.t ->
    (mode * (m * b * s * et)) Term.StructfieldAbwd.t ->
    (mode * m * s * et) Value.StructfieldAbwd.t ->
    ((string * string list) option, [ `Normal | `Cube ] located * a check option located) Abwd.t
    * (mode * (m * b * s * et)) Term.StructfieldAbwd.t =
 fun status eta ctx ty m mn ({ env; _ } as codata_args) fields tyargs fld cdf prev_etm tms ctms
     etms ->
  match cdf with
  | Codatafield
      (type f g gmode ag)
      ((_, (Adjunction { left; right; _ } as adj), fld_plus_lock, fldty) :
        _ * (mode, f, g, gmode) Modalcell.adjunction * (c, mode, g, gmode, ag) plus_lock * _) -> (
      (* A modal field whose (left adjoint) modality is nonparametric disappears at a dimension it filters nontrivially: it must be omitted from the tuple/comatch (an explicit occurrence is an error) and we skip it.  Otherwise its filter at the result dimension m is trivial and we check it normally. *)
      let (Has_filter left_filter) = Modality.filter left m in
      match Modality.filter_is_trivial m left_filter with
      | None ->
          let key = Some (Field.to_string fld, []) in
          let tms =
            (* We remove an explicit occurrence from the user's fields, so that it isn't also reported as an extra field. *)
            match Abwd.extract key tms with
            | tms, Some (_, { value = Some _; loc }) ->
                mortal ?loc (Extra_filtered_field_in_tuple (Field.to_string fld, left));
                tms
            | _, Some (_, { value = None; _ }) -> fatal (Anomaly "accessing same field twice")
            | _, None -> tms in
          check_fields status eta ctx ty m mn codata_args fields tyargs tms ctms etms
      | Some Eq -> (
          match (fldty, status, eta) with
          | Lower fldty, _, _ ->
              let ins = ins_zero m in
              (* The component of a modal field is checked in the context locked by the right adjoint of the field's adjunction (which is trivial for ordinary fields). *)
              let (Locked
                     (type bl)
                     ((ctx_plus_lock, lctx) :
                       (b, mode, g, gmode, bl) plus_lock * (gmode, a, bl) Ctx.t)) =
                Ctx.lock ctx right in
              let mkstatus lbl : (mode, b, s) status -> (gmode, bl, s) status = function
                | Kinetic -> Kinetic
                | Potential (c, args, hyp) ->
                    let args = Snoc (args, Field (left_filter, fld, D.plus_zero m, ins)) in
                    let hyp tm =
                      let ctms =
                        Bwd.Snoc
                          ( ctms,
                            Term.StructfieldAbwd.Entry
                              (fld, Term.Structfield.Lower (adj, ctx_plus_lock, tm, lbl)) ) in
                      hyp (Term.Struct { eta; dim = m; fields = ctms; energy = energy status })
                    in
                    Potential (c, args, hyp) in
              let key = Some (Field.to_string fld, []) in
              let field, tms =
                match
                  Abwd.find_opt_and_update key key
                    (fun (cube, x) -> (cube, locate_opt x.loc None))
                    tms
                with
                | Some ((cube, { value = Some tm; loc }), tms) ->
                    (match (cube.value, D.compare_zero m) with
                    | `Cube, Zero ->
                        mortal ?loc:cube.loc (Zero_dimensional_cube_abstraction "comatch")
                    | _ -> ());
                    (Some ({ value = tm; loc }, `Labeled), tms)
                | Some ((_, { value = None; _ }), _) -> fatal (Anomaly "accessing same field twice")
                | None -> (
                    match
                      Abwd.find_opt_and_update None key
                        (fun (cube, x) -> (cube, locate_opt x.loc None))
                        tms
                    with
                    | Some ((cube, { value = Some tm; loc }), tms) ->
                        (match (cube.value, D.compare_zero m) with
                        | `Cube, Zero ->
                            mortal ?loc:cube.loc (Zero_dimensional_cube_abstraction "comatch")
                        | _ -> ());
                        (Some ({ value = tm; loc }, `Unlabeled), tms)
                    | Some ((_, { value = None; _ }), _) ->
                        fatal (Anomaly "accessing same field twice")
                    | None ->
                        (* A missing field is recorded as Failed, like one that fails to typecheck. *)
                        mortal (missing_field_in_struct eta fld);
                        (None, tms)) in
              (* Record the checked (or failed) field, with its value. *)
              let add_field ctm lbl =
                ( Bwd.Snoc
                    ( etms,
                      Value.StructfieldAbwd.Entry
                        (fld, Value.Structfield.Lower (adj, lazy_eval (Ctx.env lctx) ctm, lbl)) ),
                  Bwd.Snoc
                    ( ctms,
                      Term.StructfieldAbwd.Entry
                        (fld, Term.Structfield.Lower (adj, ctx_plus_lock, ctm, lbl)) ) ) in
              let etms, ctms =
                match field with
                | None -> add_field (Term.Failed (energy status)) `Labeled
                | Some (tm, lbl) ->
                    (* Note that if any previous fields have failed, then they are Failed in prev_etm, and so if the type of this field needs to inspect the value of any of them, it fails silently. *)
                    Reporter.mortalize ~fallback:(fun () ->
                        add_field (Term.Failed (energy status)) lbl)
                    @@ fun () ->
                    (* We don't need the error-checking of tyof_field, since we are getting our fields directly from the codatatype definition and so we already know that they have the right dimensions.  So we can call directly into the helper function tyof_lower_codatafield.  Note that we pass it prev_etm, env, and tyargs that consist of values in the old context, but the return value ety is in the new degenerated context. *)
                    let ety =
                      tyof_lower_codatafield (self_values adj prev_etm tyargs)
                        (self_tyargs adj tyargs) fld adj fld_plus_lock fldty env m mn ~key:`Nokey
                    in
                    let ctm = check (mkstatus lbl status) lctx tm ety in
                    add_field ctm lbl in
              check_fields status eta ctx ty m mn codata_args fields tyargs tms ctms etms
          | Higher (fldtermctx, fldtys), Potential _, Noeta ->
              let (Fieldtype
                     (type iagx)
                     ((ic0, fldty) : (i, _, iagx, gmode) plusmap * (gmode, iagx, _) term)) =
                declared_fieldtype fldtys in
              let Eq = D.plus_uniq mn (D.plus_zero m) in
              let i = Field.dim fld in
              (* Like a lower modal field, the components of a modal higher field are checked behind a lock by the right adjoint.  We create the lock of the checked context b once, outside the recursion over pbijs, so that all the accumulated components share the same locked context type. *)
              let (Adjunction { right; _ }) = adj in
              let (Has_plus_lock (type bg) (ctx_plus_lock : (b, mode, g, gmode, bg) plus_lock)) =
                plus_lock right in
              check_higher_field status ctx ty m i codata_args fields tyargs tms ctms etms fld adj
                ctx_plus_lock
                (PlusPbijmap.build m i { build = (fun _ -> None) })
                (InsmapOf.build m i { build = (fun _ -> None) })
                (all_pbij_between m i) prev_etm fld_plus_lock fldtermctx ic0 fldty
          | Higher _, Kinetic, _ -> .))

and check_higher_field : type mode f g gmode a b bg c d m i ag iagx.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    (* Type being checked against and its data *)
    (mode, kinetic) value ->
    (* m = substitution dimension, i = intrinsic dimension *)
    m D.t ->
    i D.t ->
    (mode, m, D.zero, c, no_eta) codata_args ->
    (mode * c * D.zero * D.zero * no_eta) Term.CodatafieldAbwd.entry list ->
    (D.zero, m, m, mode normal) TubeOf.t ->
    (* As before, user terms, checked terms, value terms, and errors *)
    ((string * string list) option, [ `Normal | `Cube ] located * a check option located) Abwd.t ->
    (mode * (m * b * potential * no_eta)) Term.StructfieldAbwd.t ->
    (mode * m * potential * no_eta) Value.StructfieldAbwd.t ->
    (* Field being checked *)
    i Field.t ->
    (* Its adjunction, and the lock of the checked context b by the right adjoint, behind which its components live.  For an ordinary field these are the identity adjunction and the trivial lock. *)
    (mode, f, g, gmode) Modalcell.adjunction ->
    (b, mode, g, gmode, bg) plus_lock ->
    (* Values of this field checked so far, as terms *)
    (m, i, gmode * bg) PlusPbijmap.t ->
    (* Evaluated versions of those of them that are insertions (hence can be used) *)
    (m, i, (gmode, potential) lazy_eval option) InsmapOf.t ->
    (* Remaining pbijs to check *)
    (m, i) pbij_between Seq.t ->
    (* Term-up-until-now *)
    (mode, kinetic) value ->
    (* The unevaluated type of the current field being checked: the codatatype's context locked by the right adjoint (whose termctx is stored with the field, since the field type's closure environment lives over it), extended by the self variable annotated by the left adjoint, and degenerated by the field's intrinsic dimension. *)
    (c, mode, g, gmode, ag) plus_lock ->
    (gmode, d, ag) termctx ->
    (i, (ag, (f, D.zero) dim_entry) snoc, iagx, gmode) plusmap ->
    (gmode, iagx, kinetic) term ->
    ((string * string list) option, [ `Normal | `Cube ] located * a check option located) Abwd.t
    * (mode * (m * b * potential * no_eta)) Term.StructfieldAbwd.t =
 fun status ctx ty m intrinsic ({ env; _ } as codata_args) fields tyargs tms ctms etms fld adj
     ctx_plus_lock cvals evals pbijs prev_etm fld_plus_lock fldtermctx ic0 fldty ->
  let (Adjunction { left; right; _ }) = adj in
  (* We recurse through all the partial bijections that could be associated to this field name. *)
  match Seq.uncons pbijs with
  | Some
      ( Pbij_between
          (type r)
          (Pbij (type s h) ((fldins, fldshuf) : (m, s, h) insertion * (r, h, i) shuffle) as pbij :
            (m, i, r) pbij),
        pbijs ) ->
      (* Degenerate the context by the number of remaining dimensions for this partial bijection *)
      let r = remaining pbij in
      let (Degctx
             (type rb)
             ((plusmap, degctx, degenv) :
               (r, b, rb, mode) plusmap * (mode, a, rb) Ctx.t * (mode, r, b) env)) =
        degctx ctx r in
      (* Commute the degeneracy plusmap past the right-adjoint lock: this yields the corresponding degeneracy of the locked context bg together with the lock of the degenerated context rb, sharing the doubly-extended context rbg.  Then we lock the degenerated context to it: the component of a modal higher field is checked behind the lock by the right adjoint, like that of a lower field.  For an ordinary field all of this is trivial. *)
      let (Shift
             (type rbg)
             ((plusmap_bg, deg_plus_lock) :
               (r, bg, rbg, gmode) plusmap * (rb, mode, g, gmode, rbg) plus_lock)) =
        shift_unplus_lock r plusmap ctx_plus_lock in
      let lctx = Ctx.lock_to degctx right deg_plus_lock in
      (* To make a new status, the arguments need to be eval-readbacked into degctx, and for that to make sense the head needs to be higher-dimensional also. *)
      let newstatus : (gmode, rbg, potential) status =
        match status with
        | Potential
            (type hm aa any)
            ((head, args, hyp) :
              (hm, aa) potential_head
              * (hm, mode, any, live, kinetic) apps
              * ((mode, b, potential) term -> (hm, aa, potential) term)) ->
            (* We eval-readback the args to raise them to degctx.  We also increase the dimension of the potential_head; this happens at the bottom of the spine recursion, where the accumulated locks from any modal field projections put the contexts at the head's mode. *)
            let rec erapps : type m2 any2 x2 z2.
                (m2, x2, z2) Ctx.t ->
                (m2, r, z2) env ->
                (hm, m2, any2, live, kinetic) apps ->
                (hm, aa) potential_head * (hm, m2, any2, live, kinetic) apps =
             fun ctx degenv -> function
               | Emp ->
                   let (head : (hm, aa) potential_head) =
                     match head with
                     | Constant (c, cmode, n) ->
                         let (Plus rn) = D.plus n in
                         Constant (c, cmode, D.plus_out r rn)
                     | Meta (meta, metaenv) ->
                         let (Plus rn) = D.plus (dim_env metaenv) in
                         let d = Global.find_meta meta in
                         (* In the case of a metavariable, we eval-readback its stored environment to raise it to degctx. *)
                         Meta (meta, eval_env degenv rn (readback_env ctx metaenv d.termctx)) in
                   (head, Emp)
               | Snoc (apps, Field (filter, fldname, nk, appins)) ->
                   let fm = Modality.filter_modality filter in
                   let n = cod_left_ins appins in
                   let (Plus rn) = D.plus n in
                   let (Plus rn_k) = D.plus (D.plus_right nk) in
                   let (Plus r_nz) = D.plus (dom_ins appins) in
                   let newins = plus_ins r r_nz rn appins in
                   (* The result dimension of the projection is raised by r, so we recompute the field's filter at the new (outer) result dimension; the inner spine is raised correspondingly.  MODALTODO: for a nonparametric field this raising can interact nontrivially with the filter (only reachable when constructing (co)matches of modal higher fields, which is not yet implemented; modal higher fields are required to be parametric anyway). *)
                   let (Has_filter newfilter) = Modality.filter fm (cod_left_ins newins) in
                   (* The spine inside a modal field projection lives behind a lock by the left adjoint. *)
                   let (Locked (plus, lctx)) = Ctx.lock ctx fm in
                   let ldegenv = lock_env degenv plus in
                   let head, newapps = erapps lctx ldegenv apps in
                   (head, Snoc (newapps, Field (newfilter, fldname, rn_k, newins)))
               | Snoc
                   ( apps,
                     Arg
                       (type dom modality n m mz z)
                       ((filter_nm, implicit, arg, appins) :
                         (dom, modality, m2, n, m) Modality.filter_dim
                         * implicitness
                         * (n, dom normal) CubeOf.t
                         * (mz, m, z) insertion) ) ->
                   let n = CubeOf.dim arg in
                   let m = cod_left_ins appins in
                   let (Plus rm) = D.plus m in
                   let (Plus r_mz) = D.plus (dom_ins appins) in
                   let newins = plus_ins r r_mz rm appins in
                   let modality = Modality.filter_modality filter_nm in
                   let (Has_filter filter_sr) = Modality.filter modality r in
                   let s = Modality.filtered r filter_sr in
                   let (Plus sn) = D.plus n in
                   let filter_sn_rm = Modality.filter_plus sn rm filter_sr filter_nm in
                   (* First we readback the terms and types. *)
                   let (Locked (plus, lctx)) = Ctx.lock ctx modality in
                   let [ tms; tys ] =
                     CubeOf.pmap
                       {
                         map =
                           (fun _ [ x ] ->
                             [ readback_nf lctx x; readback_val lctx (Lazy.force x.ty) ]);
                       }
                       [ arg ] (Cons (Cons Nil)) in
                   let ldegenv = lock_env degenv plus in
                   (* Now we evaluate them in degenv to increase the dimension.  *)
                   let sldegenv =
                     act_env ldegenv (opt_op_of_opt_sface (Modality.sface_of_filter r filter_sr))
                   in
                   let etms = eval_args sldegenv sn (D.plus_out s sn) tms in
                   let etys = eval_args sldegenv sn (D.plus_out s sn) tys in
                   (* Now we have to reassociate the terms with the types to make a new cube of normals.  This is like norm_of_vals_cube, except that the types are already instantiated to dimension n, and we have only to instantiate them the rest of the way at dimension r. *)
                   let new_tm_tbl = Hashtbl.create 10 in
                   let newarg =
                     CubeOf.mmap
                       {
                         map =
                           (fun fab [ tm; ty ] ->
                             let (SFace_of_plus (ml, fa, fb)) = sface_of_plus sn fab in
                             let instargs =
                               TubeOf.build D.zero
                                 (D.zero_plus (dom_sface fa))
                                 {
                                   build =
                                     (fun fc ->
                                       let (Plus kl) = D.plus (D.plus_right ml) in
                                       Hashtbl.find new_tm_tbl
                                         (SFace_of
                                            (sface_plus_sface
                                               (comp_sface fa (sface_of_tface fc))
                                               sn kl fb)));
                                 } in
                             let ty = inst ty instargs in
                             let newtm = { tm; ty = Lazy.from_val ty } in
                             Hashtbl.add new_tm_tbl (SFace_of fab) newtm;
                             newtm);
                       }
                       [ etms; etys ] in
                   let head, newapps = erapps ctx degenv apps in
                   (head, Snoc (newapps, Arg (filter_sn_rm, implicit, newarg, newins)))
               | Snoc (_, Inst _) ->
                   fatal (Anomaly "inst in eval-readback when checking higher field") in
            let head, args = erapps ctx degenv args in
            let (Plus ni) = D.plus intrinsic in
            (* We add the current field projection to the args, with an insertion obtained by incorporating the remaining dimensions into the evaluation. *)
            let (Plus rm) = D.plus m in
            let newins = ins_plus_of_pbij fldins fldshuf rm in
            (* The Field entry crosses modes: the inner spine lives at the codatatype's mode and the projection at the left adjoint's target, and it stores the filter of the left adjoint at the (outer) result dimension.  Since we require modal higher fields to be parametric, this filter is trivial; for an ordinary field the modality itself is the identity. *)
            let (Has_filter lfilter) = Modality.filter left (cod_left_ins newins) in
            let args = Snoc (args, Field (lfilter, fld, ni, newins)) in
            (* To hypothesize a value for the current term, we insert the supposed value as the value of this field.  Note the context rbg of the supposed value is the degenerated and locked rbg instead of the original b, but this is exactly right for the value that's supposed to go in at this pbij.  *)
            let hyp (tm : (gmode, rbg, potential) term) : (hm, aa, potential) term =
              let hsf =
                Term.Structfield.Higher
                  (adj, ctx_plus_lock, PlusPbijmap.set pbij (Some (PlusFam (plusmap_bg, tm))) cvals)
              in
              let ctms = Bwd.Snoc (ctms, Entry (fld, hsf)) in
              hyp (Term.Struct { eta = Noeta; dim = m; fields = ctms; energy = energy status })
            in
            Potential (head, args, hyp) in
      (* Get the user's supplied term for this partial bijection *)
      let key = Some (Field.to_string fld, strings_of_pbij pbij) in
      (* Record the checked (or failed) term for this partial bijection, and if there are no remaining dimensions, its value. *)
      let add_val ctm =
        let cvals = PlusPbijmap.set pbij (Some (PlusFam (plusmap_bg, ctm))) cvals in
        let evals =
          match D.compare_zero r with
          | Pos _ -> evals
          | Zero ->
              let Eq = eq_of_zero_shuffle fldshuf in
              InsmapOf.set fldins (Some (lazy_eval (Ctx.env lctx) ctm)) evals in
        (evals, cvals) in
      let tm, tms =
        match
          Abwd.find_opt_and_update key key (fun (cube, x) -> (cube, locate_opt x.loc None)) tms
        with
        | Some ((cube, { value = Some tm; loc }), tms) ->
            (match (cube.value, D.compare_zero m) with
            | `Cube, Zero -> mortal ?loc:cube.loc (Zero_dimensional_cube_abstraction "comatch")
            | _ -> ());
            (Some { value = tm; loc }, tms)
        | Some ((_, { value = None; _ }), _) -> fatal (Anomaly "accessing same method twice")
        (* Higher fields cannot be positional *)
        | None ->
            (* A missing method is recorded as Failed, like one that fails to typecheck. *)
            mortal (Missing_method_in_comatch (fld, Some pbij));
            (None, tms) in
      let evals, cvals =
        match tm with
        | None -> add_val (Term.Failed Potential)
        | Some tm ->
            (* Go into the location of the field right away, so that errors in dimension calculations will be labeled by the right field. *)
            with_loc tm.loc @@ fun () ->
            (* We trap any errors produced by 'tyof_field' or 'check', adding them instead to the list of accumulated errors, recording this method as Failed, and going on.  Note that if any previous fields have failed, then they are Failed in prev_etm, and so if the type of this field needs to inspect the value of any of them, it fails silently. *)
            Reporter.mortalize ~fallback:(fun () -> add_val (Term.Failed Potential)) @@ fun () ->
            let shuf : (mode, r, h, i) Norm.shuffleable =
              Nontrivial
                {
                  shuffle = fldshuf;
                  deg_env =
                    (fun adj tctx r_k e ->
                      let (Locked (plus, lctx)) = Ctx.lock ctx (Modalcell.adj_right adj) in
                      eval_env (lock_env degenv plus) r_k (readback_env lctx e tctx));
                } in
            (* The shuffleable degenerates the codatatype's parameters; the self value and its boundary we degenerate here, since the field type is applied to them only after that degeneration.  The self value is substituted for the self *variable*, which lies behind the locks by the right and then the left adjoint, so we transport it there along the adjunction unit first and degenerate it in that doubly locked context.  The boundary instantiates the field type, by projecting this field from it; since the type of a component stays behind the lock by the right adjoint (unlike that of a projection, which is keyed back into the ambient context by the counit), so must its instantiation, so we transport and degenerate the boundary in the same way (see self_tyargs).  (For an ordinary field the unit is an identity cell and both locks are trivial.) *)
            let (Plus r_m) = D.plus m in
            let (Locked (rplus, ulctx)) = Ctx.lock ctx right in
            let (Locked (lplus, uflctx)) = Ctx.lock ulctx left in
            let fdegenv = lock_env (lock_env degenv rplus) lplus in
            let dtyargs =
              TubeOf.mmap
                { map = (fun _ [ nf ] -> degenerate_normal uflctx fdegenv nf) }
                [ self_tyargs adj tyargs ] in
            let values =
              let (Adjunction { unit; _ }) = adj in
              let vs = TubeOf.plus_cube (val_of_norm_tube tyargs) (CubeOf.singleton prev_etm) in
              degenerate_value_cube uflctx fdegenv r_m
                (CubeOf.mmap { map = (fun _ [ v ] -> act_value v (id_deg D.zero) unit) } [ vs ])
            in
            (* Evaluate the type for this instance of the field (behind the lock by the right adjoint, hence with no counit keying), and check the user's term against it in the locked degenerated context. *)
            let ety =
              tyof_higher_codatafield values dtyargs r_m fld adj env fldins ~shuf fld_plus_lock
                fldtermctx ic0 fldty ~key:`Nokey in
            let ctm = check newstatus lctx tm ety in
            add_val ctm in
      check_higher_field status ctx ty m intrinsic codata_args fields tyargs tms ctms etms fld adj
        ctx_plus_lock cvals evals pbijs prev_etm fld_plus_lock fldtermctx ic0 fldty
  | None ->
      let plusdim = D.zero_plus m in
      (* The stored environment and values of a modal higher field live behind the lock by the right adjoint, so we lock the ambient environment by it (a no-op for ordinary fields). *)
      let env = lock_env (Ctx.env ctx) ctx_plus_lock in
      let deg = id_deg (D.plus_out (dim_env env) plusdim) in
      let etms =
        Bwd.Snoc
          ( etms,
            Entry
              (fld, Higher (lazy { adj; vals = evals; intrinsic; plusdim; env; deg; terms = cvals }))
          ) in
      let ctms = Bwd.Snoc (ctms, Entry (fld, Higher (adj, ctx_plus_lock, cvals))) in
      check_fields status Noeta ctx ty m (D.plus_zero m) codata_args fields tyargs tms ctms etms

and synth : type mode a b s.
    ?nosynth:Code.t Asai.Diagnostic.t ->
    (* A callback to execute as soon as we discover the type, especially if this is before synthesizing the term, in case a caller needs that type to (for instance) install in a metavariable.  We pass it into recursive calls ONLY if the type synthesized by that recursive call would be the SAME as the type synthesized by this call (so, for instance, not into synthesizing the discriminee of a match or the function of an application, but yes into synthesizing a *branch* of a nondependent match). *)
    ?synthed:((mode, kinetic) value -> unit) ->
    (mode, b, s) status ->
    (mode, a, b) Ctx.t ->
    a synth located ->
    (mode, b, s) term * (mode, kinetic) value =
 fun ?nosynth ?synthed status ctx tm ->
  let mode = Ctx.mode ctx in
  let synth_loc = tm.loc in
  (* We keep a flag to ensure that the ?synthed callback isn't called again at the end if it was called from a recursive call or from a branch of this function. *)
  let synth_called = ref false in
  (* This helper is for calls from this function, including the one at the end. *)
  let call_synthed ty =
    match (!synth_called, synthed) with
    | false, Some synthed ->
        synthed ty;
        synth_called := true
    | _ -> () in
  (* When we delegate instead, by passing the callback down to a recursive call, we mark it as called when it fires so that we don't redundantly fire it again with the same type at the end.  Note we can't just pass down call_synthed, since a recursive call may legitimately fire the callback more than once (synth_nondep_match does, when an earlier branch is rejected), and only the last of those is the real type. *)
  let synthed =
    Option.map
      (fun f ty ->
        synth_called := true;
        f ty)
      synthed in
  let go () =
    match (tm.value, status) with
    | Var i, _ -> (
        (* We look up the raw variable index in the context.  This returns its De Bruijn level (which we don't need), its value, its annotating modality, and the information that goes into its De Bruijn index (insertion and plus_with_locks). *)
        match Ctx.lookup ctx i with
        | Aliased { value; dirt; modality; plus = plus_tgt } -> (
            Positivity.record dirt;
            (* Since an alias has no corresponding variable, we have to read its value back into the current context to get a term.  You might think we could store this readback lazily in the alias context entry so as to avoid recomputing it at every use, but that would be hard to degenerate in degctx.  In practice, alias terms are (almost?) always single let-rec metavariables with trivial environment, so readback of them should be fast. *)
            let (Plus_with_locks (_, locks)) = plus_tgt in
            let lock = Locks.cod locks in
            match (Modality.compare modality lock, Modalcell.find_unique modality lock) with
            | Eq, _ ->
                let tm = readback_nf ctx value in
                ( (realize status tm : (mode, b, s) term),
                  (act_value (Lazy.force value.ty) (id_deg D.zero) (Modalcell.id2 mode)
                    : (mode, kinetic) value) )
            | _, Some (Unique cell) ->
                (* If it requires a nontrivial key, we have to modify the readback context. *)
                let (Any_ctx actx) = Ctx.remove_locks ctx plus_tgt in
                let (Has_plus_lock plus_src) = plus_lock modality in
                let lctx = Ctx.lock_to actx modality plus_src in
                let tm = readback_nf lctx value in
                ( realize status (Term.Key { tm; cell; plus_tgt; plus_src }),
                  act_value (Lazy.force value.ty) (id_deg D.zero) cell )
            | Neq, None -> fatal (Missing_key (modality, lock)))
        | Found (Lookup { result; value; dirt; modality; filter; insert; plus = plus_tgt }) -> (
            (* If this is a let-bound variable whose value contains occurrences of currently-being-defined constants, record that for any active occurrence-analysis scope. *)
            Positivity.record dirt;
            (* We extract the composite locking modality. *)
            let (Any_ctx ctx) = Ctx.remove_locks ctx plus_tgt in
            let (Plus_with_locks (_, locks)) = plus_tgt in
            let lock = Locks.cod locks in
            (* To produce its term as a variable (or illusory field access) we have to replace the lock-containing context by a single lock by its annotating modality. *)
            let (Has_plus_lock plus_src) = plus_lock modality in
            let tm, ty =
              match result with
              | `Var (_, fa) ->
                  ( Term.Var (Index (insert, fa, filter, plus_with_locks_of_plus_lock plus_src)),
                    value.ty )
              | `Field (_, field) ->
                  (* TODO: Double-check that this zero is correct *)
                  let ins = ins_zero D.zero in
                  (* Illusory field-access variables always refer to the top face.  They are used only for record fields, which are never modal, so the projecting modality is the identity. *)
                  let (Inserted (n, _)) = inserted insert (Ctx.tctx ctx) in
                  (* The self-variable and its field projection live at the variable's own mode (its annotating modality's source); the ambient Key later transports to the context mode. *)
                  let dmode = Modality.src modality in
                  ( Term.Field
                      ( Kinetic,
                        modal_id dmode
                          (Var
                             (Index
                                (insert, id_sface n, filter, plus_with_locks_of_plus_lock plus_src))),
                        field,
                        ins ),
                    Lazy.from_val
                      (tyof_field (Modality.id dmode) value.tm (Lazy.force value.ty) field ins) )
            in
            (* Any keys supplied explicitly by the user have been stripped off already, but we can insert an identity key or a unique key as well. *)
            match (Modality.compare modality lock, Modalcell.find_unique modality lock) with
            | Eq, _ ->
                (* If the two modalities are equal, we still technically need an "identity key" substitution to replace the lock-containing context with a lock-only context -- otherwise known as generalized weakening. *)
                ( realize status (weaken_gen plus_src tm plus_tgt : (mode, b, kinetic) term),
                  (act_value (Lazy.force ty) (id_deg D.zero) (Modalcell.id2 mode)
                    : (mode, kinetic) value) )
            | _, Some (Unique cell) ->
                (* And if the key is unique, we act by that key. *)
                ( realize status (Term.Key { tm; cell; plus_tgt; plus_src }),
                  act_value (Lazy.force ty) (id_deg D.zero) cell )
            | Neq, None ->
                (* If the modalities are not equal, and the key is not unique, then the user should have given an explicit key. *)
                fatal (Missing_key (modality, lock))))
    | Const name, _ -> (
        (* If this is one of the constants currently being defined, record the occurrence for any active occurrence-analysis scope (e.g. the argument telescope of a datatype constructor, or the value of a let binding). *)
        Positivity.record_const name;
        let (Definition { mode; ty; parametric; _ }) = Global.find_const name in
        match Modal.Mode.compare mode (Ctx.mode ctx) with
        | Eq ->
            let (Wrap locks) = Ctx.total_locks ctx in
            (* We regard the context as unlocked if there is a cell from the identity to its locks: if they are the identity themselves, or the mode theory finds some cell, or, if it can't enumerate them, a unique one.  (It isn't clear what the right condition is.) *)
            let unlocked =
              match Modality.compare (Modality.id mode) locks with
              | Eq -> true
              | Neq -> (
                  match Modalcell.find_all (Modality.id mode) locks with
                  | Some (All (_ :: _)) -> true
                  | Some (All []) | Some Incompatible -> false
                  | None -> Option.is_some (Modalcell.find_unique (Modality.id mode) locks)) in
            (match (parametric, unlocked) with
            (* If the context is locked, then nonparametric constants are not allowed.  *)
            | `Nonparametric, false -> fatal (Locked_constant (PConstant name))
            (* Thus, if one of the currently-being-defined constants is encountered in a locked context, they *must* be parametric. *)
            | `Maybe_parametric, false -> Global.set_parametric name
            (* On the other hand, if the context is not locked and we encounter a nonparametric constant, then the current constants must be nonparametric.  (The Global.set functions handle checking for conflicts between requirements of parametricness of the current definitions.) *)
            | `Nonparametric, true -> Global.set_nonparametric (Some name)
            | _ -> ());
            (realize status (Const name), eval_term (Emp (mode, D.zero)) ty)
        | Neq -> fatal (Mode_mismatch (`User, "synthesizing constant", mode, None, Ctx.mode ctx)))
    | Field (tm, fld, lock), _ -> (
        (* To take a field of something, the type of the something must be a record-type that contains such a field, possibly substituted to a higher dimension and instantiated.  For a modal field the term is synthesized in a context locked by the left adjoint of the field's adjunction, which the user must specify (since we don't yet know the field's adjunction, different types could reuse the field name).  An unannotated projection uses the identity modality. *)
        (* tyof_field_withname verifies that fm is the left adjoint of the field's adjunction, so the resulting type is keyed by the counit into the ambient context. *)
        let synth_field : type dom f. (dom, f, mode) Modality.t -> _ =
         fun fm ->
          let (Locked (plus_lock, lctx)) = Ctx.lock ctx fm in
          let stm, sty = synth Kinetic lctx tm in
          let project () =
            (* A function can't be projected from, so if the term belongs to an implicit function-type, we first insert all of its leading implicit arguments, as for an ellipsis. *)
            let stm, sty =
              match view_type sty "synthesizing field projection" with
              | Canonical (_, Pi { implicit = `Implicit; _ }, _, _) ->
                  synth_ellipsis ~doing:`Insert lctx { value = stm; loc = tm.loc } sty
                    (locate_opt tm.loc (Synth tm.value))
                    (tm.loc, locate_opt tm.loc (`More_ellipsis `Insert), locate_opt tm.loc `Explicit)
              | _ -> (stm, sty) in
            let etm = eval_term (Ctx.env lctx) stm in
            let WithIns (fld, ins), newty = tyof_field_withname fm lctx etm sty fld in
            (Term.Field (Kinetic, Modal (fm, plus_lock, stm), fld, ins), newty) in
          (* If the type of the term is stuck on a metavariable, we don't know what fields it has, so we postpone the projection, as for applications in postpone_apps. *)
          if stuck_after_retry sty then
            let rty =
              make_unif ctx (universe mode D.zero) synth_loc
                (Some (Dependent "type of postponed field projection")) in
            let erty = eval_term (Ctx.env ctx) rty in
            let ptm =
              postpone_problem ctx ~stuck:sty erty synth_loc
                ~run:(fun () ->
                  let ptm, pty = project () in
                  check_synthesized ctx ptm pty erty synth_loc)
                ~report:(fun () ->
                  mortal ?loc:tm.loc
                    (Undetermined_record_type (PTerm (lctx, stm), PVal (lctx, sty), fld))) in
            (realize status ptm, erty)
          else
            let ptm, newty = project () in
            (realize status ptm, newty) in
        match lock with
        | None -> synth_field (Modality.id (Ctx.mode ctx))
        | Some lockname -> (
            match Modality.of_name_tgt (Ctx.mode ctx) lockname.value with
            | Error e -> modality_fatal "field projection locking annotation" (e :> modality_error)
            | Ok (Wrap fm) -> synth_field fm))
    | Key (tm, keyname), _ -> (
        match Modalcell.of_name (Ctx.mode ctx) keyname with
        | Ok (Wrap cell) -> (
            let src, tgt = (Modalcell.vsrc cell, Modalcell.vtgt cell) in
            match find_plus_with_locks (Ctx.tctx ctx) tgt with
            | Some (Found_plus_with_locks plus_tgt) ->
                let (Replaced (newctx, plus_src)) =
                  Ctx.replace_locks ctx (Hidden_variable `Key) plus_tgt src in
                let tm, sty = synth Kinetic newctx tm in
                ( realize status (Key { tm; cell; plus_tgt; plus_src }),
                  act_value sty (deg_zero D.zero) cell )
            | None ->
                let (Wrap ctx_lock) = Ctx.total_locks ctx in
                fatal ?loc:keyname.loc (Key_mismatch (cell, ctx_lock)))
        | Error e -> modalcell_fatal "checking key" (e :> modality_error))
    | UU umode, _ -> (
        match Modal.Mode.compare umode mode with
        | Eq -> (realize status (Term.UU (mode, D.zero)), universe mode D.zero)
        | Neq -> fatal (Mode_mismatch (`User, "synthesizing universe", umode, None, mode)))
    | Pi (xs, implicit, modality, dom, cod), _ -> (
        match Modality.of_name_tgt mode modality.value with
        | Error e -> modality_fatal "synthesizing pi-type" (e :> modality_error)
        | Ok (Wrap (type dom modality) (modality : (dom, modality, mode) Modality.t)) ->
            if not (Modality.tangible modality) then fatal (Intangible_modality modality);
            let (Locked (plus, lctx)) = Ctx.lock ctx modality in
            (* These user-level pi-types are always dimension zero, so the domain must be a zero-dimensional type.  It is shared by all the variables, so we check and evaluate it only once.  If it fails to typecheck, we record it as Failed and bind the variables at a failed type, as for a failed parameter (see check_tel), so as to go on and report any errors in the codomain. *)
            let cdom, edom =
              Reporter.mortalize
                ~fallback:(fun () -> (Term.Failed Kinetic, failed_type (Modality.src modality)))
                (fun () ->
                  let cdom = check Kinetic lctx dom (universe (Modality.src modality) D.zero) in
                  (cdom, eval_term (Ctx.env lctx) cdom)) in
            (* Each variable is bound at the same evaluated domain, since values don't change under weakening.  The domain *term* of each variable after the first lives in the context extended by the earlier ones and locked by the modality, so it is the weakening of the previous one under that lock. *)
            let rec bind : type a b c ac bm.
                (mode, a, b) Ctx.t ->
                (b, mode, modality, dom, bm) plus_lock ->
                (dom, bm, kinetic) term ->
                (a, c, ac) Raw.Namevec.t ->
                ac check located ->
                (mode, b, kinetic) term =
             fun ctx plus_src cdom xs cod ->
              match xs with
              | [] -> check Kinetic ctx cod (universe mode D.zero)
              | x :: xs ->
                  let newctx = Ctx.ext ctx modality x.value edom in
                  let (Locked (newplus, _)) = Ctx.lock newctx modality in
                  let plus_tgt =
                    plus_with_locks_of_dim_plus_lock D.zero (Modality.filter_zero modality) newplus
                  in
                  let newcdom = weaken_gen plus_src cdom plus_tgt in
                  pi ~implicit
                    (singleton_variables D.zero (View.hinted x.value edom))
                    (Modal (modality, plus_src, cdom))
                    (bind newctx newplus newcdom xs cod) in
            (realize status (bind ctx plus cdom xs cod), universe mode D.zero))
    | HigherPi (xs, implicit, modality, dom, cod), _ -> (
        match Modality.of_name_tgt mode modality.value with
        | Error e -> modality_fatal "synthesizing higher pi-type" (e :> modality_error)
        | Ok (Wrap (type dom modality) (modality : (dom, modality, mode) Modality.t)) -> (
            let (Locked (plus, lctx)) = Ctx.lock ctx modality in
            let cdom, domty = synth Kinetic lctx dom in
            let edom = eval_term (Ctx.env lctx) cdom in
            match view_type domty "higher pi domain" with
            | Canonical
                (type hmode m k km)
                ((_, UU (_dmode, k), ins, edoms) :
                  (hmode, kinetic) head
                  * (dom, k, m) canonical
                  * (km, k, m) insertion
                  * (D.zero, km, km, dom normal) TubeOf.t) -> (
                let Eq = eq_of_ins_zero ins in
                (* The dimension k of the domain is the *filtered* dimension of the pi-type.  In particular, since filtering is idempotent, k must itself be stable under filtering by the modality. *)
                let (Has_filter kfilter) = Modality.filter modality k in
                match D.compare (Modality.filtered k kfilter) k with
                | Neq -> fatal (Invalid_higher_function "domain dimension is not modally filtered")
                | Eq ->
                    let cdomt =
                      TubeOf.mmap { map = (fun _ [ x ] -> readback_nf lctx x) } [ edoms ] in
                    let cdoms = TubeOf.plus_cube cdomt (CubeOf.singleton cdom) in
                    let edomt = TubeOf.mmap { map = (fun _ [ x ] -> x.tm) } [ edoms ] in
                    let edoms = TubeOf.plus_cube edomt (CubeOf.singleton edom) in
                    (* The domain is shared by all the variables, so we have checked it only once.  Each variable is bound at the same evaluated cube of domains, while the cube of domain terms of each variable after the first is the weakening of the previous one behind the lock, as for an ordinary pi-type. *)
                    let rec bind : type a1 b1 c ac bm.
                        (mode, a1, b1) Ctx.t ->
                        (b1, mode, modality, dom, bm) plus_lock ->
                        (k, (dom, bm, kinetic) term) CubeOf.t ->
                        (a1, c, ac) Raw.Namevec.t ->
                        ac synth located ->
                        (mode, b1, kinetic) term * (mode, kinetic) value =
                     fun ctx plus cdoms xs cod ->
                      match xs with
                      | [] -> synth Kinetic ctx cod
                      | { value = x; loc = _ } :: xs -> (
                          let _, binds = dom_vars ctx modality edoms in
                          let newctx = Ctx.cube_vis ctx kfilter x binds in
                          let (Locked (newplus, _)) = Ctx.lock newctx modality in
                          let plus_tgt = plus_with_locks_of_dim_plus_lock k kfilter newplus in
                          let newcdoms =
                            CubeOf.mmap
                              { map = (fun _ [ tm ] -> weaken_gen plus tm plus_tgt) }
                              [ cdoms ] in
                          let ccod, codty = bind newctx newplus newcdoms xs cod in
                          match view_type codty "higher pi codomain" with
                          | Canonical
                              (type hmode n2 m2 nm2)
                              ((_, UU (codmode, n), ins', ecodt) :
                                (hmode, kinetic) head
                                * (mode, n2, m2) canonical
                                * (nm2, n2, m2) insertion
                                * (D.zero, nm2, nm2, mode normal) TubeOf.t) -> (
                              let Eq = eq_of_ins_zero ins' in
                              (* The dimension n of the codomain is the outer (unfiltered) dimension of the pi-type: its filtering must be the domain dimension k. *)
                              let (Has_filter nfilter) = Modality.filter modality n in
                              match
                                ( D.compare (Modality.filtered n nfilter) k,
                                  Modal.Mode.compare codmode mode )
                              with
                              | Neq, _ ->
                                  fatal
                                    (Invalid_higher_function "invalid single codomain dimension")
                              | _, Neq ->
                                  fatal
                                    (Mode_mismatch (`User, "higher pi codomain", codmode, None, mode))
                              | Eq, Eq ->
                                  let ccods =
                                    let build : type j.
                                        (j, n2) sface -> (j, dom * modality * mode * b1) CodFam.t =
                                     fun s ->
                                      match pface_of_sface s with
                                      | `Id Eq -> Cod (nfilter, ccod)
                                      | `Proper t ->
                                          let (Filter_sface (fb, sfilter)) =
                                            Modality.filter_sface nfilter s in
                                          let sctx =
                                            Ctx.cube_vis ctx
                                              (Modality.filter_idempotent sfilter)
                                              x (CubeOf.subcube fb binds) in
                                          (* As for the domains of an instantiated higher function-type, No_such_level indicates that some boundary of the codomain used an unavailable variable. *)
                                          let cod =
                                            Reporter.try_with ~fatal:(fun d ->
                                                match d.message with
                                                | No_such_level _ ->
                                                    fatal ?loc:cod.loc
                                                      (Invalid_higher_function
                                                         "invalid codomain scope")
                                                | _ -> fatal_diagnostic d)
                                            @@ fun () -> readback_nf sctx (TubeOf.find ecodt t)
                                          in
                                          Cod (sfilter, cod) in
                                    CodCube.build n { build } in
                                  let tyargstbl = Hashtbl.create 10 in
                                  let tyargs =
                                    TubeOf.build D.zero (D.zero_plus n)
                                      {
                                        build =
                                          (fun t ->
                                            let j = dom_tface t in
                                            let t' = sface_of_tface t in
                                            let (Filter_sface (fb, tfilter)) =
                                              Modality.filter_sface nfilter t' in
                                            let ctm =
                                              Term.Pi
                                                {
                                                  x =
                                                    singleton_variables (dom_sface fb)
                                                      (View.hinted x (CubeOf.find edoms fb));
                                                  filter = tfilter;
                                                  (* The boundary of an implicit higher function-type consists of implicit function-types. *)
                                                  implicit;
                                                  doms =
                                                    Modal (modality, plus, CubeOf.subcube fb cdoms);
                                                  cods = CodCube.subcube t' ccods;
                                                } in
                                            let tm = eval_term (Ctx.env ctx) ctm in
                                            let tyargs =
                                              TubeOf.build D.zero (D.zero_plus j)
                                                {
                                                  build =
                                                    (fun v ->
                                                      Hashtbl.find tyargstbl
                                                        (Tface_of
                                                           (tface_comp_sface t (sface_of_tface v))));
                                                } in
                                            let ty = inst (universe mode j) tyargs in
                                            let arg = { tm; ty = Lazy.from_val ty } in
                                            Hashtbl.add tyargstbl (Tface_of t) arg;
                                            arg);
                                      } in
                                  ( Pi
                                      {
                                        x = singleton_variables k (View.hinted x edom);
                                        filter = nfilter;
                                        implicit;
                                        doms = Modal (modality, plus, cdoms);
                                        cods = ccods;
                                      },
                                    inst (universe mode n) tyargs ))
                          | _ -> fatal (Invalid_higher_function "invalid single codomain")) in
                    let tm, ty = bind ctx plus cdoms xs cod in
                    (realize status tm, ty))
            | _ -> fatal (Invalid_higher_function "invalid single domain")))
    | ( InstHigherPi
          (type n nb an)
          ((n', doms, cod) : n D.pos * (a, nb, an) Raw.tel * an check located),
        _ ) ->
        let n = D.pos n' in
        (* The telescope of domains is divided into successive pi-types, each taking as many domains as the cube of its filtered dimension has faces.  Each one gets its modality from its first domain, and if that shares the type of the previous domain, as in "(x y : A) →⁽ᵉ⁾ B", from that one. *)
        let rec pis : type a b r ar.
            (mode, a, b) Ctx.t ->
            (a, r, ar) Raw.tel ->
            mode inst_prev option ->
            ar check located ->
            (mode, b, kinetic) term =
         fun ctx doms prev cod ->
          match (doms, prev) with
          | Emp, _ ->
              (* We check the codomain against universe 0, since it should be fully instantiated. *)
              check Kinetic ctx cod (universe mode D.zero)
          | Ext (_, _, modality, _, _), _ -> (
              match Modality.of_name_tgt mode modality.value with
              | Error e -> modality_fatal "synthesizing higher pi-type" (e :> modality_error)
              | Ok (Wrap modality) -> group modality ctx doms None cod)
          | Same _, Some (Inst_prev { modality; edom; loc; implicit; single = true }) ->
              group modality ctx doms (Some (edom, loc, implicit)) cod
          | Same (x, _), Some (Inst_prev { single = false; _ }) ->
              fatal
                (Invalid_higher_function
                   ("a primary domain with boundaries can't be shared by several variables, such as "
                   ^ Option.value x ~default:"_"))
          | Same _, None -> fatal (Anomaly "Same at the start of a telescope")
        (* Check one pi-type, at a given modality, whose domains start the given telescope.  The previous evaluated domain is supplied when the group starts with a domain that shares it. *)
        and group : type dom modality a b r ar.
            (dom, modality, mode) Modality.t ->
            (mode, a, b) Ctx.t ->
            (a, r, ar) Raw.tel ->
            ((dom, kinetic) value * Asai.Range.t option * implicitness) option ->
            ar check located ->
            (mode, b, kinetic) term =
         fun modality ctx doms prev cod ->
          (* The dimension annotating the arrow is the outer (unfiltered) dimension n.  We filter it by the modality to obtain the dimension k of the cube of domains. *)
          let (Has_filter (type kf) (nfilter : (dom, modality, mode, kf, n) Modality.filter_dim)) =
            Modality.filter modality n in
          let k = Modality.filtered n nfilter in
          let kfilter = Modality.filter_idempotent nfilter in
          (* The pi-type is implicit exactly when its primary domain is, which we record when we reach it. *)
          let pi_implicit = ref `Explicit in
          let (Locked (plus, lctx)) = Ctx.lock ctx modality in
          let domstbl = Hashtbl.create 10 in
          let varstbl = Hashtbl.create 10 in
          (* We check the domains by traversing the faces of the filtered dimension k, consuming entries of the raw telescope as we go and raising an error if there are too few.  The state of the traversal carries the current context along with a witness of its raw length and the remaining telescope, which keeps the raw indices of the telescope entries aligned with the context. *)
          let module S = struct
            (* The state also remembers the evaluated type of the previous domain, its location, and its implicitness, in case the next one shares it. *)
            type _ t =
              | State : {
                  xctx : (dom, 'ac, 'e) Ctx.t;
                  plus : (a, 'c, 'ac) N.plus;
                  tele : ('ac, 'r, ar) Raw.tel;
                  prev : ((dom, kinetic) value * Asai.Range.t option * implicitness) option;
                }
                  -> 'c t

            (* The next domain: its variable, its evaluated type, location, and implicitness, and the rest of the telescope. *)
            type _ entry =
              | Entry :
                  string option
                  * (dom, kinetic) value
                  * Asai.Range.t option
                  * implicitness
                  * ('ac N.suc, 'r, ar) Raw.tel
                  -> 'ac entry
          end in
          let module Build = NICubeOf.Traverse (S) in
          let build : type left m.
              (m, kf) sface -> left S.t -> (left, m, binder_name) Build.fwrap_left =
           fun s (State { xctx; plus = ac; tele; prev }) ->
            let (Entry (x, edom, domloc, implicit, rest)) : _ S.entry =
              match tele with
              | Emp -> fatal (Not_enough_domains k)
              | Ext (x, implicit, dmod, dom, rest) ->
                  (* All the domains of a pi-type have its modality. *)
                  (match Modality.of_name_tgt mode dmod.value with
                  | Error e -> modality_fatal "synthesizing higher pi-type" (e :> modality_error)
                  | Ok (Wrap dmod) -> (
                      match Modality.compare dmod modality with
                      | Eq -> ()
                      | Neq ->
                          fatal ?loc:dom.loc
                            (Modality_mismatch (`User, "synthesizing higher pi-type", modality, dmod))
                      ));
                  (* We check the domains against universe 0, since they should be fully instantiated. *)
                  let cdom = check Kinetic xctx dom (universe (Modality.src modality) D.zero) in
                  Entry (x, eval_term (Ctx.env xctx) cdom, dom.loc, implicit, rest)
              (* A domain that shares the type of the previous one, which was checked in the scope outside both of them, has the same evaluated type and implicitness. *)
              | Same (x, rest) -> (
                  match prev with
                  | Some (edom, domloc, implicit) -> Entry (x, edom, domloc, implicit, rest)
                  | None -> fatal (Anomaly "Same at the start of a telescope")) in
            (* The boundary domains must be implicit, and the primary one determines the implicitness of the pi-type. *)
            (match (is_id_sface s, implicit) with
            | Some _, _ -> pi_implicit := implicit
            | None, `Implicit -> ()
            (* An explicit domain where a boundary domain is needed is presumably a primary domain, so the boundary domains before it are missing. *)
            | None, `Explicit -> fatal ?loc:domloc (Not_enough_domains k));
            let m = dom_sface s in
            (* Further errors here should also be reported on the relevant domain term. *)
            with_loc domloc @@ fun () : (left, m, binder_name) Build.fwrap_left ->
            (* No_such_level indicates a readback failure, meaning that some domain or boundary was not defined in the correct context (e.g. used unavailable variables). *)
            Reporter.try_with ~fatal:(fun d ->
                match d.message with
                | No_such_level _ ->
                    fatal ?loc:d.explanation.loc (Invalid_higher_function "invalid domain scope")
                | _ -> fatal_diagnostic d)
            @@ fun () : (left, m, binder_name) Build.fwrap_left ->
            let dom, tyargs =
              match D.compare_zero m with
              | Zero ->
                  ( readback_val lctx edom,
                    (TubeOf.empty D.zero : (D.zero, m, m, dom normal) TubeOf.t) )
              (* If the dimension of this domain is supposed to be positive, the supplied domain must be fully instantiated by at least that dimension (perhaps more, since it could come from something higher-dimensional).  We pull off those instantiation arguments. *)
              | Pos m -> (
                  match split_inst m (view_term edom) with
                  | Some (Head_apps (head, Any args), tyargs) ->
                      (* After spliting off those instantiation arguments, we read back the rest of the type in the *original* context, to make sure it makes sense there and yield the term domain. *)
                      (readback_neu lctx head args, tyargs)
                  | None -> fatal (Invalid_higher_function "invalid domain")) in
            (* Then we check that the instantiation arguments we pulled off are each equal to the corresponding *variable* from the earlier domains. *)
            TubeOf.miter
              {
                it =
                  (fun t [ arg ] ->
                    match
                      retrying (fun () ->
                          equal_nf xctx arg
                            (Hashtbl.find varstbl (SFace_of (comp_sface s (sface_of_tface t)))))
                    with
                    | Ok () -> ()
                    | Error _ -> fatal (Invalid_higher_function "invalid domain boundary"));
              }
              [ tyargs ];
            (* We "return" the domain term by adding it to a hashtbl. *)
            Hashtbl.add domstbl (SFace_of s) dom;
            (* I think we want the identity modalities here since this is temporary for adding a bunch of domains to the same context. *)
            let idm = Modality.id (Ctx.mode xctx) in
            let newctx = Ctx.ext xctx idm x edom in
            (* We also get and store the normal corresponding to this variable, for checking the tyargs of later domains. *)
            (match Ctx.lookup newctx (Top, None) with
            | Found (Lookup { value; modality; plus = Plus_with_locks (_, locks); _ }) -> (
                (* The modality and lock must be trivial since we just added it. *)
                match (Modality.compare_id modality, Modality.compare_id (Locks.cod locks)) with
                | Eq, Eq -> Hashtbl.add varstbl (SFace_of s) value
                | _ -> fatal (Anomaly "invalid modalities when checking InstHigherPi"))
            | Aliased _ -> fatal (Anomaly "alias when checking InstHigherPi"));
            Fwrap
              ( NFamOf (View.hinted x edom),
                State
                  {
                    xctx = newctx;
                    plus = Suc ac;
                    tele = rest;
                    prev = Some (edom, domloc, implicit);
                  } ) in
          (* We don't care about the produced context, since its checked length is wrong.  We want just one cube of variables, the total raw length added to the previous one, and the leftover telescope.  *)
          let (Wrap (xs, State { xctx = _; plus = af; tele = rest; prev = last })) =
            Build.build_left k { build } (State { xctx = lctx; plus = Zero; tele = doms; prev })
          in
          let pi_implicit = !pi_implicit in
          let cdoms = CubeOf.build k { build = (fun s -> Hashtbl.find domstbl (SFace_of s)) } in
          let _, binds =
            dom_vars ctx modality
              (CubeOf.mmap { map = (fun _ [ x ] -> eval_term (Ctx.env lctx) x) } [ cdoms ]) in
          let xsv = Variables (D.zero, D.zero_plus k, xs) in
          let newctx = Ctx.vis ctx kfilter D.zero (D.zero_plus k) xs binds af in
          (* The codomain is the rest of the pi-types, if there are any domains left, and otherwise the supplied codomain.  A domain left that shares the type of the primary one can only start a pi-type if this one had no boundary domains. *)
          let ccod =
            let prev =
              Option.map
                (fun (edom, loc, implicit) ->
                  Inst_prev
                    {
                      modality;
                      edom;
                      loc;
                      implicit;
                      single =
                        (match D.compare_zero k with
                          | Zero -> true
                          | Pos _ -> false)
                        || Endpoints.totally_nullary k;
                    })
                last in
            pis newctx rest prev cod in
          with_loc cod.loc @@ fun () ->
          Reporter.try_with ~fatal:(fun d ->
              match d.message with
              | No_such_level _ ->
                  fatal ?loc:d.explanation.loc (Invalid_higher_function "invalid codomain scope")
              | _ -> fatal_diagnostic d)
          @@ fun () ->
          (* It must also be fully instantiated at at least the total dimension. *)
          match split_inst n' (eval_term (Ctx.env newctx) ccod) with
          | None -> fatal (Invalid_higher_function "invalid codomain")
          | Some (Head_apps (head, Any args), tyargs) ->
              (* After spliting off those instantiation arguments, we read back the rest of the type to yield the top-dimensional codomain. *)
              let cod = readback_neu newctx head args in
              (* To get the lower-dimensional codomains, and the instantation arguments of the whole pi-type, we iterate through the split-off tyargs. *)
              let [ ecods; piargs ] =
                let map : type m.
                    (m, D.zero, n, n) tface ->
                    (m, (mode normal, Tlist.nil) Tlist.cons) CubeOf.Heter.hft ->
                    ( m,
                      ( [ `Neu of mode head_apps | `Val of (mode, kinetic) value ],
                        ((mode, b, kinetic) term, Tlist.nil) Tlist.cons )
                      Tlist.cons )
                    CubeOf.Heter.hft =
                 fun s [ { tm; ty } ] ->
                  (* The type of this argument must *also* be instantiated at the correct dimension; we want the not-instantiated part. *)
                  let cod =
                    match D.compare_zero (dom_tface s) with
                    | Zero -> `Val (Lazy.force ty)
                    | Pos m -> (
                        match split_inst m (view_term (Lazy.force ty)) with
                        | Some (head_apps, _) ->
                            (* I don't think we need to check that the instantiation arguments are correct or do anything with them; since this was obtained from typechecking the given cod, they *must* be correct. *)
                            `Neu head_apps
                        | None ->
                            (* Is this ever possible, or is it a bug? *)
                            fatal (Invalid_higher_function "invalid codomain weirdness")) in
                  (* The value of this argument must be read back and abstracted over the appropriate variables, namely the modal filtering of its face of the cube of variables. *)
                  let s = sface_of_tface s in
                  let (Filter_sface (fb, sfilter)) = Modality.filter_sface nfilter s in
                  let codxs = sub_variables fb xsv in
                  let (Any_ctx codctx) =
                    Ctx.variables_vis ctx
                      (Modality.filter_idempotent sfilter)
                      codxs (CubeOf.subcube fb binds) in
                  let body = readback_at Kinetic codctx tm (Lazy.force ty) in
                  [ cod; Term.Lam (codxs, dom_sface s, sfilter, pi_implicit, body) ] in
                TubeOf.pmap { map } [ tyargs ] (Cons (Cons Nil)) in
              (* We build the cube of codomains by reading back the lower-dimensional ones in a context extended by the appropriate partial cube of variables, and adding the top-dimensional one. *)
              let cods =
                let build : type m. (m, n) sface -> (m, dom * modality * mode * b) CodFam.t =
                 fun s ->
                  match pface_of_sface s with
                  | `Proper t -> (
                      let (Filter_sface (fb, sfilter)) = Modality.filter_sface nfilter s in
                      let (Any_ctx codctx) =
                        Ctx.variables_vis ctx
                          (Modality.filter_idempotent sfilter)
                          (sub_variables fb xsv) (CubeOf.subcube fb binds) in
                      match TubeOf.find ecods t with
                      | `Neu (Head_apps (head, Any args)) ->
                          Cod (sfilter, readback_neu codctx head args)
                      | `Val ty -> Cod (sfilter, readback_val codctx ty))
                  | `Id Eq -> Cod (nfilter, cod) in
                CodCube.build n { build } in
              (Inst
                 ( Kinetic,
                   Pi
                     {
                       x = xsv;
                       filter = nfilter;
                       implicit = pi_implicit;
                       doms = Modal (modality, plus, cdoms);
                       cods;
                     },
                   piargs )
                : (mode, b, kinetic) term) in
        (realize status (pis ctx doms None cod), universe mode D.zero)
    | App _, _ ->
        (* If there's at least one application, we slurp up all the applications and then iterate through them. *)
        let fn, args = spine { value = Synth tm.value; loc = tm.loc } in
        let stm, sty = synth_or_check_apps ctx fn args None in
        (realize status stm, sty)
    | Act (str, fa, Some { value = Synth x; loc }), _ ->
        let x = { value = x; loc } in
        let mode = Ctx.mode ctx in
        if not (Modal.Mode.allows_deg (Ctx.mode ctx) fa) then
          fatal (Nonparametric_mode_degeneracy (str.value, mode));
        let (Maybe_locked (lctx, plus_src, cell)) =
          Ctx.maybe_lock ctx (Modalcell.parametric_locker mode) fa in
        (* We pass on the "nosynth" error, so that we can look through multiple degeneracies before noticing a nonsynthesizing term. *)
        let sx, ety = synth ?nosynth Kinetic lctx x in
        let ex = eval_term (Ctx.env lctx) sx in
        let sty =
          with_loc x.loc @@ fun () -> act_ty ex ety fa cell ~err:(low_dim_arg_err str.value) in
        ( realize status
            (Term.Act
               ( Kinetic,
                 Term.Key { tm = sx; cell; plus_tgt = plus_with_no_locks mode; plus_src },
                 fa,
                 (sort_of_ty ctx (view_type sty "synth act"), canonical_head sx) )),
          sty )
    | Act _, _ -> fatal_or nosynth (Nonsynthesizing "argument of degeneracy")
    | Asc (tm, ty), _ -> (
        (* First we check the type ascription speculatively, since there are alternatives if it fails.  However, if it fails only due to dependent errors, then it might actually be correct once those errors are fixed, so we don't go on to do anything else. *)
        match check_ascription ctx ty with
        | Error asc_errs -> (
            (* If the ascribed type doesn't typecheck, *and* if the term itself happens to already be synthesizing, we can proceed to try to synthesize it.  If that succeeds, we report the errors in the ascription but can go on with the entire rest of the term using the type thereby synthesized.  This will rarely happen in normal use, since there is no need to ascribe a term that's already synthesizing, but with some alternative frontends it may. *)
            match tm.value with
            | Synth stm -> (
                match Control.speculate (fun () -> synth status ctx (locate_opt tm.loc stm)) with
                | Ok (result, ps) ->
                    Reporter.release asc_errs;
                    Reporter.release ps;
                    result
                | Error ps ->
                    Reporter.release asc_errs;
                    Reporter.replay ps)
            | _ -> Reporter.replay asc_errs)
        | Ok cty ->
            let ety = eval_term (Ctx.env ctx) cty in
            (* The ascription will be the type of the entire term, so we pass it into the callback.  We do this before typechecking the term, in case that term depends on having a metavariable's type installed. *)
            call_synthed ety;
            (* If the term fails to typecheck, it is Failed, but it still has the ascribed type, so that the rest of the term can go on using that type. *)
            let ctm =
              Reporter.mortalize ~fallback:(fun () -> Term.Failed (energy status)) @@ fun () ->
              check status ctx tm ety in
            (ctm, ety))
    | AscLam ({ value = x; loc = _ }, implicit, modality, dom, body), _ -> (
        match Modality.of_name_tgt mode modality.value with
        | Error e -> modality_fatal "synthesizing ascribed lambda" (e :> modality_error)
        | Ok (Wrap (type dom modality) (modality : (dom, modality, mode) Modality.t)) ->
            let (Locked (plus, lctx)) = Ctx.lock ctx modality in
            let cdom = check Kinetic lctx dom (universe (Modality.src modality) D.zero) in
            let edom = eval_term (Ctx.env lctx) cdom in
            let newctx = Ctx.ext ctx modality x edom in
            (* We get the normal corresponding to the new variable.  The modality must be the one we added it with, and the lock must be trivial since we just added it. *)
            let xnf : dom normal =
              match Ctx.lookup newctx (Top, None) with
              | Found (Lookup { value; modality = xmod; plus = Plus_with_locks (_, xlocks); _ })
                -> (
                  match
                    (Modality.compare xmod modality, Modality.compare_id (Locks.cod xlocks))
                  with
                  | Eq, Eq -> value
                  | _ -> fatal (Anomaly "invalid modalities when checking AscLam"))
              | Aliased _ -> fatal (Anomaly "alias when checking AscLam") in
            let xs = singleton_variables D.zero (View.hinted x edom) in
            let filter = Modality.filter_zero modality in
            let newstatus : (mode, (b, (modality, D.zero) dim_entry) snoc, s) status =
              match status with
              | Kinetic -> Kinetic
              | Potential (c, args, hyp) ->
                  let arg = CubeOf.singleton xnf in
                  Potential
                    ( c,
                      Snoc (args, Arg (filter, implicit, arg, ins_zero D.zero)),
                      fun tm -> hyp (Lam (xs, D.zero, Modality.filter_zero modality, implicit, tm))
                    ) in
            let cbody, scod = synth newstatus newctx body in
            let ty =
              eval_term (Ctx.env ctx)
                (pi ~implicit
                   (singleton_variables D.zero (View.hinted x edom))
                   (Modal (modality, plus, cdom))
                   (readback_val newctx scod)) in
            (Lam (xs, D.zero, filter, implicit, cbody), ty))
    | Let (x, modality, v, body), _ ->
        (* The synthesized type of the body will be the type of the let-binding, so we pass in the 'synthed' callback. *)
        let ctm, Not_none ety =
          synth_or_check_let ?nosynth ?synthed status ctx x modality v body None in
        (* The synthesized type of the body is also correct for the whole let-expression, because it was synthesized in a context where the variable is bound not just to its type but to its value, so it doesn't include any extra level variables (i.e. it can be silently "strengthened"). *)
        (ctm, ety)
    | Letrec (vtys, vs, body), _ ->
        (* The synthesized type of the body will be the type of the let-binding, so we pass in the 'synthed' callback. *)
        let ctm, Not_none ety =
          synth_or_check_letrec ?nosynth ?synthed status ctx vtys vs body None in
        (* The synthesized type of the body is also correct for the whole let-expression, because it was synthesized in a context where the variable is bound not just to its type but to its value, so it doesn't include any extra level variables (i.e. it can be silently "strengthened"). *)
        (ctm, ety)
    | Letonly (k, clauses, body), _ ->
        let ctm, ety = synth_letonly ctx k clauses body in
        (realize status ctm, ety)
    | Match _, Kinetic ->
        emit (Bare_case_tree_construct "match");
        (* A match in a kinetic synthesizing position, we can treat like a let-binding that returns the bound (metavariable) value.  Of course we can shortcut the binding by just inserting the metavariable as the result.  This code is copied and modified from synth_or_check_let.  Note that in this case there is no evident way to give the metavariable a type before defining it, which means that with_meta_definition won't be able to set it to anything; but this shouldn't be a problem since there is also no name for this metavariable and hence no way for the user to refer to it in the body, so it doesn't need to have a type or a value. *)
        let meta =
          Meta.make_def (`Bare "match") (Ctx.mode ctx) (Ctx.raw_length ctx) (Ctx.tctx ctx) Potential
        in
        let tmstatus = Potential (Meta (meta, Ctx.env ctx), Emp, fun x -> x) in
        (* First we bind the meta to a specific error value, so that if it is referred to before we have installed its type below, the user gets a meaningful bug report. *)
        Global.add_meta_error meta (Typeless_meta (meta, `Bare));
        (* We wrap the supplied ?synthed callback so that if the type is deduced before the entire term is typechecked, we go ahead and install it immediately into the metavariable, in case some other part of typechecking the term depends on it. *)
        let synthed svty =
          Option.iter (fun f -> f svty) synthed;
          let vty = readback_val ctx svty in
          let termctx = readback_ctx ctx in
          Global.add_meta meta ~termctx ~tm:`Axiom ~ty:vty ~energy:Potential in
        let sv, svty = synth ~synthed tmstatus ctx tm in
        Global.set_meta meta sv;
        (Term.Meta (meta, Global_meta, Kinetic), svty)
    | Match { tm; window; sort = `Explicit motive; branches; refutables = _; highers }, Potential _
      -> synth_dep_match ?synthed status ctx tm window branches highers motive
    | Match { tm; window; sort = `Implicit; branches; refutables = _; highers }, Potential _ ->
        emit (Matching_wont_refine ("match in synthesizing position", None));
        synth_nondep_match ?synthed status ctx tm window branches highers None
    | Match { tm; window; sort = `Nondep i; branches; refutables = _; highers }, Potential _ ->
        synth_nondep_match ?synthed status ctx tm window branches highers i
    | Fail e, _ -> fatal e
    | SFirst (alts, arg), _ ->
        let sty = Option.map (fun arg -> snd (synth status ctx (locate_opt tm.loc arg))) arg in
        let vsty = Option.map (fun sty -> view_type sty "synth_first") sty in
        (* The errors from alternatives that failed are reported only if they all fail. *)
        let rec go errs = function
          | [] ->
              if Bwd.is_empty errs then
                fatal
                  (Choice_mismatch (Option.fold ~some:(fun sty -> PVal (ctx, sty)) ~none:PUnit sty))
              else Reporter.replay errs
          | (test, alt, passthru) :: alts -> (
              match (vsty, test) with
              | Some (Canonical (_, Data { constrs = data_constrs; _ }, _, _)), `Data constrs ->
                  if
                    List.for_all
                      (fun constr ->
                        Bwd.exists (fun (data_constr, _) -> constr = data_constr) data_constrs)
                      constrs
                  then try_alt errs alt passthru alts
                  else go errs alts
              | Some (Canonical (_, Codata { fields = codata_fields; _ }, _, _)), `Codata fields ->
                  if
                    List.for_all
                      (fun field ->
                        Bwd.exists
                          (fun (CodatafieldAbwd.Entry (codata_field, _)) ->
                            field = Field.to_string codata_field)
                          codata_fields)
                      fields
                  then try_alt errs alt passthru alts
                  else go errs alts
              | _, `Any -> try_alt errs alt passthru alts
              | None, `Data _ | None, `Codata _ -> fatal (Anomaly "SFirst mismatch")
              | _ -> go errs alts)
        and try_alt errs alt passthru alts =
          let check_alt () = synth status ctx (locate_opt tm.loc alt) in
          if passthru then
            (* A failed alternative is backtracked, since we go on to try others. *)
            match Control.capture check_alt with
            | Ok result -> result
            | Error alt_errs -> go (Bwd.append errs (Bwd.to_list alt_errs)) alts
          else check_alt () in
        go Emp alts
    | Calc (x, rest), _ ->
        let idm = Modality.id mode in
        let cx, ty = synth Kinetic ctx x in
        let cty = readback_val ctx ty in
        let env = Ctx.env ctx in
        let ex = eval_term env cx in
        let nx : mode normal = { tm = ex; ty = Lazy.from_val ty } in
        let creflx = Term.Act (Kinetic, cx, deg_zero Hott.dim, (`Other, `Other)) in
        let idty = act_value ty (deg_zero Hott.dim) (Modalcell.id2 mode) in
        let ididcty =
          Term.Act
            ( Kinetic,
              Term.Act (Kinetic, cty, deg_zero Hott.dim, (`Other, `Other)),
              deg_zero Hott.dim,
              (`Other, `Other) ) in
        let (Plus hh) = D.plus Hott.dim in
        (* We check this first, rather than at each step, so that it is reported only once. *)
        let _ = Hott.tube nx nx <|> Unimplemented "equational reasoning under -parametric" in
        (* If a term in the chain, or the proof of a step, fails to typecheck, we go on to check the rest of the chain, but then the whole calculation fails.  When a term fails, there is nothing to check the steps on either side of it against, so we skip them; the previous term is None in that case. *)
        let failed = ref false in
        let fail () =
          failed := true;
          Term.Failed Kinetic in
        let _, nz, xeqz =
          List.fold_left
            (fun (cy, ny, xeqy) (z, yeqz) ->
              match
                Reporter.mortalize
                  ~fallback:(fun () -> None)
                  (fun () -> Some (check Kinetic ctx z ty))
              with
              | None -> (cy, None, fail ())
              | Some cz -> (
                  let ez = eval_term env cz in
                  match ny with
                  | None -> (cz, Some { tm = ez; ty = Lazy.from_val ty }, fail ())
                  | Some ny ->
                      Reporter.mortalize ~fallback:(fun () ->
                          (cz, Some { tm = ez; ty = Lazy.from_val ty }, fail ()))
                      @@ fun () ->
                      (* The new last term of the chain (which is the previous one if this step is definitional), its value, and the proof of equality from x to it. *)
                      let cy, ny, xeqy =
                        match yeqz with
                        | Some (yeqz, dir) -> (
                            let nz : mode normal = { tm = ez; ty = Lazy.from_val ty } in
                            let forward () =
                              let yztube =
                                Hott.tube ny nz
                                <|> Unimplemented "equational reasoning without -hott" in
                              let idyz = inst idty yztube in
                              let cyeqz = check Kinetic ctx yeqz idyz in
                              let pqtube =
                                Hott.tube12 hh cx cx creflx cy cz cyeqz
                                <|> Unimplemented "equational reasoning without -hott" in
                              ( cz,
                                nz,
                                app
                                  (Field
                                     ( Kinetic,
                                       modal_id mode (Inst (Kinetic, ididcty, pqtube)),
                                       Field.intern "trr" Hott.dim,
                                       id_ins D.zero (D.zero_plus Hott.dim) ))
                                  idm (plus_no_lock mode) xeqy ) in
                            let reversed () =
                              let zytube =
                                Hott.tube nz ny
                                <|> Unimplemented "equational reasoning without -hott" in
                              let idzy = inst idty zytube in
                              let czeqy = check Kinetic ctx yeqz idzy in
                              let pqtube =
                                Hott.tube12 hh cx cx creflx cz cy czeqy
                                <|> Unimplemented "equational reasoning without -hott" in
                              ( cz,
                                nz,
                                app
                                  (Field
                                     ( Kinetic,
                                       modal_id mode (Inst (Kinetic, ididcty, pqtube)),
                                       Field.intern "trl" Hott.dim,
                                       id_ins D.zero (D.zero_plus Hott.dim) ))
                                  idm (plus_no_lock mode) xeqy ) in
                            match dir with
                            (* A step marked as reversed is checked only in the reversed orientation. *)
                            | `Reversed -> reversed ()
                            | `Plain -> (
                                match Control.capture forward with
                                | Ok result -> result
                                (* If that didn't work, we backtrack and try reversing the equality and checking that instead. *)
                                | Error errs -> (
                                    match Control.capture reversed with
                                    | Ok result -> result
                                    (* But if that also fails, we report only the errors from the forwards direction (unless the reversed check hit a bug, which [capture] passes through). *)
                                    | Error _ -> Reporter.replay errs)))
                        | None -> (
                            with_loc z.loc @@ fun () ->
                            match retrying (fun () -> equal_at ctx ny.tm ez ty) with
                            | Ok () -> (cy, ny, xeqy)
                            | Error _ -> fatal (Calc_error (PString "unequal term"))) in
                      (cy, Some ny, xeqy)))
            (cx, Some nx, creflx) rest in
        if !failed then fatal (Dependent "failed calculation step");
        let nz = nz <|> Anomaly "missing term in successful calculation" in
        let xztube = Hott.tube nx nz <|> Unimplemented "equational reasoning without -hott" in
        (realize status xeqz, inst idty xztube) in
  with_loc tm.loc @@ fun () ->
  Annotate.ctx status ctx (locate_opt tm.loc (Synth tm.value));
  let restm, resty = go () in
  Annotate.ty ctx resty;
  Annotate.tm ctx restm;
  call_synthed resty;
  (restm, resty)

(* Given something that can be applied, its type, and a list of arguments, check the arguments in appropriately-sized groups. *)
and synth_apps : type mode a b.
    ?inst_done:int ->
    (mode, a, b) Ctx.t ->
    (mode, b, kinetic) term located ->
    (mode, kinetic) value ->
    a check located ->
    (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list ->
    (mode, b, kinetic) term * (mode, kinetic) value =
 fun ?(inst_done = 0) ctx sfn sty fn args ->
  match args with
  (* An ellipsis does as many steps as it can, so we deal with it separately. *)
  | (l, ({ value = (`Ellipsis | `More_ellipsis _) as e; _ } as arg), i) :: rest -> (
      let doing =
        match e with
        | `Ellipsis -> `Either
        | `More_ellipsis d -> (d :> [ `Either | `Insert | `Instantiate ]) in
      let tm, ty = synth_ellipsis ~doing ctx sfn sty fn (l, arg, i) in
      let fn = locate_opt l (Synth (App (fn, arg, i))) in
      match rest with
      | [] -> (tm, ty)
      | _ :: _ -> synth_apps ctx { value = tm; loc = l } ty fn rest)
  (* If the type of the function is stuck on a metavariable, we don't know what to do yet. *)
  | _ when stuck_after_retry sty -> postpone_apps ctx sfn sty fn args
  | _ -> (
      (* To determine what to do, we inspect the (fully instantiated) *type* of the function being applied.  Failure of view_type here is really a bug, not a user error: the user can try to check something against an abstraction as if it were a type, but our synthesis functions should never synthesize (say) a lambda-abstraction as if it were a type. *)
      (* We count the dimensions instantiated so far in this spine, for the names of the faces of the instantiation arguments (see synth_inst). *)
      let next_inst_done = ref 0 in
      let asfn, aty, afn, aargs =
        match view_type sty "synthesizing application spine" with
        (* The obvious thing we can "apply" is an element of a pi-type. *)
        | Canonical (_, Pi { x; filter; implicit; doms; cods }, ins, tyargs) -> (
            let Eq = eq_of_ins_zero ins in
            match (implicit, args) with
            (* Applying an implicit function to an explicit argument first applies it to new placeholders for a cube of implicit arguments, without consuming the argument. *)
            | `Implicit, (_, { value = `Arg _; _ }, { value = `Explicit; _ }) :: _ ->
                synth_app ~insert:(insertion ctx sfn x) ctx filter implicit sfn doms cods tyargs fn
                  args
            (* A dot does the same, and is consumed. *)
            | `Implicit, (l, ({ value = `Dot; _ } as arg), i) :: rest ->
                synth_app ~insert:(insertion ctx sfn x) ctx filter implicit { sfn with loc = l }
                  doms cods tyargs
                  (locate_opt l (Synth (App (fn, arg, i))))
                  rest
                (* Otherwise we apply it to a cube of arguments.  Any faces of an implicit cube that aren't supplied are placeholders for implicit arguments. *)
            | _ ->
                let missing =
                  match implicit with
                  | `Implicit -> Some (insertion ctx sfn x)
                  | `Explicit -> None in
                synth_app ?missing ctx filter implicit sfn doms cods tyargs fn args)
        (* We can also "apply" a higher-dimensional *type*, leading to a (further) instantiation of it.  Here the number of arguments must exactly match *some* integral instantiation. *)
        | Canonical (_, UU _, _, tyargs) ->
            next_inst_done := inst_done + 1;
            synth_inst ~inst_done ctx sfn tyargs fn args
        (* Something that synthesizes a type that isn't a pi-type or a universe cannot be applied to anything, but this is a user error, not a bug. *)
        | _ ->
            fatal ?loc:sfn.loc
              (Applying_nonfunction_nontype (PTerm (ctx, sfn.value), PVal (ctx, sty))) in
      (* synth_app and synth_inst fail if there aren't enough arguments.  If they used up all the arguments, we're done; otherwise we continue with the rest of the arguments. *)
      match aargs with
      | [] -> (asfn.value, aty)
      | _ :: _ ->
          with_loc asfn.loc (fun () ->
              Annotate.ctx Kinetic ctx afn;
              Annotate.ty ctx aty;
              Annotate.tm ctx asfn.value);
          synth_apps ~inst_done:!next_inst_done ctx asfn aty afn aargs)

(* The location and error code of the placeholders inserted for a cube of implicit arguments of a function, named after the variable of its function-type.  The function is displayed without any implicit arguments it has already been applied to, since those are usually ones inserted before this one. *)
and insertion : type mode a b n.
    (mode, a, b) Ctx.t ->
    (mode, b, kinetic) term located ->
    n variables ->
    Asai.Range.t option * Code.t =
 fun ctx sfn x ->
  let rec strip : (mode, b, kinetic) term -> (mode, b, kinetic) term = function
    | App (_, fn, _, _, `Implicit, _) -> strip fn
    | tm -> tm in
  ( sfn.loc,
    Undetermined_implicit_argument
      (option_of_binder_name (top_variable x), PTerm (ctx, strip sfn.value)) )

(* Apply something to an ellipsis: if its type is an implicit function-type, insert placeholders for all of its leading cubes of implicit arguments; if it is a higher-dimensional type of arity zero, instantiate it at all of its leading nullary dimensions.  These don't combine: once we have done one of them, as recorded by [doing], we continue only with that one, so that inserting the implicit arguments of a function whose codomain is a higher-dimensional type doesn't also instantiate that type.  If we haven't done either yet, there must be one to do.  If the type is stuck on a metavariable, we postpone the rest of the work, remembering what we were doing. *)
and synth_ellipsis : type mode a b.
    doing:[ `Either | `Insert | `Instantiate ] ->
    (mode, a, b) Ctx.t ->
    (mode, b, kinetic) term located ->
    (mode, kinetic) value ->
    a check located ->
    Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located ->
    (mode, b, kinetic) term * (mode, kinetic) value =
 fun ~doing ctx sfn sty fn (l, arg, i) ->
  let applied = locate_opt l (Synth (App (fn, arg, i))) in
  if stuck_after_retry sty then
    let value =
      match doing with
      | `Either -> `Ellipsis
      | (`Insert | `Instantiate) as d -> `More_ellipsis d in
    postpone_apps ctx sfn sty fn [ (l, { arg with value }, i) ]
  else
    let step : ((mode, b, kinetic) term located * (mode, kinetic) value * _) option =
      match (view_type sty "synthesizing ellipsis", doing) with
      | ( Canonical (_, Pi { x; filter; implicit = `Implicit; doms; cods }, ins, tyargs),
          (`Either | `Insert) ) ->
          let Eq = eq_of_ins_zero ins in
          let asfn, aty, _, _ =
            synth_app ~insert:(insertion ctx sfn x) ctx filter `Implicit { sfn with loc = l } doms
              cods tyargs applied [] in
          Some (asfn, aty, `Insert)
      | Canonical (_, UU _, _, tyargs), (`Either | `Instantiate) -> (
          let n = TubeOf.inst tyargs in
          match D.compare_zero n with
          | Pos _ when Endpoints.totally_nullary n ->
              let asfn, aty, _, _ =
                synth_inst ctx { sfn with loc = l } tyargs applied
                  [ (l, { arg with value = `Dot }, i) ] in
              Some (asfn, aty, `Instantiate)
          | _ -> None)
      | _ -> None in
    match (step, doing) with
    | Some (asfn, aty, doing), _ -> synth_ellipsis ~doing ctx asfn aty fn (l, arg, i)
    | None, `Either -> fatal ?loc:arg.loc Invalid_ellipsis_application
    | None, (`Insert | `Instantiate) -> (sfn.value, sty)

(* This is a common subroutine for synth_app and synth_inst that picks up a whole cube of arguments and checks their types.  The checked arguments are evaluated lazily, since often their values aren't needed (e.g. if the codomain is non-dependent).  Since in one case we need a cube of lazy values and the other case a cube of normals, we let the caller choose, given each lazy value and its type. *)
and synth_arg_cube : type dom modality mode a b n c.
    ?implicit:implicitness ->
    ?insert:Asai.Range.t option * Code.t ->
    ?missing:Asai.Range.t option * Code.t ->
    ?label_prefix:string ->
    not_enough:Reporter.Code.t ->
    which:string ->
    (mode, a, b) Ctx.t ->
    (dom, modality, mode) Modality.t ->
    ((dom, kinetic) lazy_eval -> (dom, kinetic) value -> c) ->
    (n, (dom, kinetic) value) CubeOf.t ->
    Asai.Range.t option
    * a check located
    * (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list ->
    ((n, dom, modality, mode, b, kinetic) modal_term_cube * (n, c) CubeOf.t)
    * (Asai.Range.t option
      * a check located
      * (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list) =
 fun ?(implicit = `Explicit) ?insert ?missing ?label_prefix ~not_enough ~which ctx modality choose
     doms (sfnloc, fn, args) ->
  (* Based on the dimension of the application and whether the first argument is implicit, decide whether we are taking a whole cube of arguments or only one argument with the boundary synthesized from it. *)
  let module TakenArgs = struct
    type t =
      | Take
      | Given :
          Asai.Range.t option * (n, 'k, 'nk) D.plus * (D.zero, 'nk, 'nk, dom normal) TubeOf.t
          -> t
      | Placeholders : Asai.Range.t option * Code.t -> t
      (* Inserting a cube of implicit arguments: all of them are placeholders, and no arguments are consumed. *)
      | Insert : Asai.Range.t option * Code.t -> t
      (* Braced arguments supplying faces of the cube in order (and the primary argument, if the function-type is explicit), with the others to be placeholders (see stream_arg). *)
      | Stream : t
  end in
  let n = CubeOf.dim doms in
  let (Locked (plus, lctx)) = Ctx.lock ctx modality in
  (* The arguments are consumed from a mutable state, which also accumulates the raw function applied to them so far. *)
  let state = ref (sfnloc, fn, args) in
  let consume () =
    match !state with
    | _, f, (l, t, impl) :: ts -> state := (l, locate_opt l (Synth (App (f, t, impl))), ts)
    | _, _, [] -> fatal (Anomaly "no argument to consume") in
  let current () =
    let _, _, ts = !state in
    ts in
  (* In a function application, braced arguments supply the faces of the cube in order, each either the next one or labelled by the face it supplies, as in "{0 ≔ a} {2 ≔ p}", skipping any faces in between.  They supply the faces of an implicit cube, or the boundary faces of an explicit one, whose top face is its primary argument.  Faces that aren't supplied are placeholders.  An implicit cube ends after its top face, or at a ".", which is consumed, or before anything else.  Since the faces are traversed in the same order, we deal with the arguments as we reach their faces (see below). *)
  let faces =
    lazy
      (let faces = ref [] in
       CubeOf.miter { it = (fun fa [ _ ] -> faces := SFace_of fa :: !faces) } [ doms ];
       List.rev !faces) in
  (* The position of a face in that order, given its label. *)
  let face_index (label : string located) : int =
    let key : n sface_of option =
      match sface_of_string label.value with
      | Some (Any_sface fa) -> (
          match D.compare (cod_sface fa) n with
          | Eq -> Some (SFace_of fa)
          | Neq -> None)
      | None -> None in
    let rec find i = function
      | [] -> None
      | f :: fs -> if Some f = key then Some i else find (i + 1) fs in
    match find 0 (Lazy.force faces) with
    | Some i -> i
    | None ->
        fatal ?loc:label.loc
          (Invalid_face_argument ("no face " ^ label.value ^ " in this cube of arguments")) in
  (* Where a label lies relative to the face at a given position: negative if earlier, zero if the same, positive if later.  In a function application the label is a face of the cube.  In an instantiation it is instead a face of the whole tube of instantiation arguments, like the faces of a cube variable belonging to the instantiated type, and the caller gives the prefix of the names of the faces in this cube: a top character for each dimension already instantiated, and the endpoint of this cube.  Since the arguments come in increasing order of their faces, we can compare a label with a face in this cube by comparing their names. *)
  let label_cmp (label : string located) (i : int) : int =
    match label_prefix with
    | None -> compare (face_index label) i
    | Some prefix ->
        let (SFace_of fa) = List.nth (Lazy.force faces) i in
        let here = prefix ^ string_of_sface fa in
        let top =
          String.concat "" (List.init (String.length here) (fun _ -> Endpoints.to_string None))
        in
        (match sface_of_string label.value with
        | Some _ when String.length label.value = String.length here && label.value <> top -> ()
        | _ ->
            fatal ?loc:label.loc
              (Invalid_face_argument ("no face " ^ label.value ^ " in this instantiation")));
        String.compare label.value here in
  let primary_error loc =
    fatal ?loc
      (Unexpected_implicitness
         ( `Implicit,
           "argument",
           match D.compare_zero n with
           | Zero -> "the function-type is explicit"
           | Pos _ -> "expecting explicit primary " ^ which ^ " argument" )) in
  let order_error (label : string located) =
    fatal ?loc:label.loc
      (Invalid_face_argument
         ("face "
         ^ label.value
         ^
         match label_prefix with
         | None ->
             " is out of order or repeated: faces must be given in order, and a dot starts the next cube"
         | Some _ -> " is out of order or repeated: faces must be given in order")) in
  (* Whether the arguments of the current cube have ended, so that the remaining faces are placeholders. *)
  let ended = ref false in
  (* The argument to supply the face at a given position, or None if it is a placeholder. *)
  let stream_arg (i : int) (is_top : bool) : a check located option =
    (* Even if its boundary has ended, an explicit cube still has its primary argument. *)
    if !ended && not (implicit = `Explicit && is_top) then None
    else
      match (implicit, is_top, current ()) with
      (* The primary argument of an explicit cube. *)
      | `Explicit, true, (_, { value = `Arg t; loc }, { value = `Explicit; _ }) :: _ ->
          consume ();
          Some { value = t; loc }
      | `Explicit, true, (_, { value = `Face (label, _); _ }, _) :: _ -> (
          let c = label_cmp label i in
          if c < 0 then order_error label
          else
            match label_prefix with
            | None ->
                fatal ?loc:label.loc
                  (Invalid_face_argument
                     ("the primary argument of an explicit function can't be labelled: "
                     ^ label.value))
            | Some prefix ->
                let (SFace_of fa) = List.nth (Lazy.force faces) i in
                let here = prefix ^ string_of_sface fa in
                fatal ?loc:label.loc
                  (Invalid_face_argument
                     (if c = 0 then
                        "an explicit instantiation argument can't be labelled: " ^ label.value
                      else
                        "the explicit instantiation argument for face "
                        ^ here
                        ^ " must come before face "
                        ^ label.value)))
      | `Explicit, true, (_, { loc; _ }, { value = `Implicit; _ }) :: _ -> primary_error loc
      | `Explicit, _, (_, { value = `Dot; loc }, _) :: _ ->
          fatal ?loc
            (Invalid_face_argument "a dot can't supply the primary argument of an explicit function")
      | `Explicit, true, (_, { loc; _ }, _) :: _ -> fatal ?loc Invalid_ellipsis_application
      | `Explicit, true, [] -> fatal not_enough
      (* A face supplied in braces, either the next one or labelled. *)
      | _, _, (_, { value = `Arg t; loc }, { value = `Implicit; _ }) :: _ ->
          consume ();
          Some { value = t; loc }
      | _, _, (_, { value = `Face (label, t); loc }, _) :: _ ->
          let c = label_cmp label i in
          if c = 0 then (
            consume ();
            Some { value = t; loc })
          else if c > 0 then None
          else order_error label
      (* A dot ends an implicit cube, and is consumed. *)
      | `Implicit, _, (_, { value = `Dot; _ }, _) :: _ ->
          consume ();
          ended := true;
          None
      (* Anything else ends the cube, or the boundary of an explicit cube, without being consumed. *)
      | _, _, _ ->
          ended := true;
          None in
  let missing =
    match missing with
    | Some missing -> missing
    | None -> (sfnloc, Nonsynthesizing ("primary argument with implicit " ^ which ^ " boundaries"))
  in
  let taken_args : TakenArgs.t =
    match (args, D.compare_zero n, Endpoints.totally_nullary n) with
    | _ when Option.is_some insert ->
        let loc, err = Option.get insert in
        Insert (loc, err)
    | [], _, _ -> fatal not_enough
    (* Braced arguments supply the faces of the cube in order (see stream_arg). *)
    | (_, _, { value = `Implicit; _ }) :: _, _, _ -> Stream
    | (_, _, { value = `Explicit; loc }) :: _, _, _ when implicit = `Implicit ->
        fatal ?loc
          (Unexpected_implicitness
             ( `Explicit,
               "argument",
               "the function-type is implicit, so its argument must be in braces" ))
    (* If the cube would have only one element (i.e. it is 0-dimensional or consists entirely of nullary dimensions) take a whole cube. *)
    | _, Zero, _ | _, _, true -> Take
    (* Otherwise, the first argument must be explicit.  If it is synthesizing, we can get the boundary from its type. *)
    | (_, { value = `Arg (Synth toptm); loc }, { value = `Explicit; _ }) :: _, Pos _, false
      when synth_has_synth toptm -> (
        (* We synthesize its type, extract the instantiation arguments, and store them to fill in the boundary arguments. *)
        let _, argty = synth Kinetic lctx (locate_opt loc toptm) in
        (* If its type is stuck on a metavariable, we can't yet see its instantiation arguments, so we leave placeholders for the boundary, to be determined by comparing their instantiation with that type once it is known. *)
        if stuck_after_retry argty then
          Placeholders
            (loc, Nonsynthesizing ("primary argument with implicit " ^ which ^ " boundaries"))
        else
          let (Full_tube argtyargs) = get_tyargs argty "primary argument" in
          (* A function of one dimension can be applied to a primary argument of a *higher* dimension, since a cube is also a square.  So we require only that the dimension of argtyargs factors through the application dimension. *)
          match D.factor (TubeOf.inst argtyargs) (CubeOf.dim doms) with
          | Some (Factor nk) -> Given (loc, nk, argtyargs)
          | None ->
              fatal ~severity:Asai.Diagnostic.Error ?loc
                (Insufficient_dimension
                   { needed = CubeOf.dim doms; got = TubeOf.inst argtyargs; which }))
    (* If it isn't, the boundary has to be determined by something else, so we leave placeholders for it, as if the user had written them. *)
    | (_, { value = `Arg _; loc }, { value = `Explicit; _ }) :: _, Pos _, false ->
        Placeholders
          (loc, Nonsynthesizing ("primary argument with implicit " ^ which ^ " boundaries"))
    | (_, { loc; _ }, { value = `Explicit; _ }) :: _, Pos _, false ->
        fatal ?loc (Nonsynthesizing ("primary argument with implicit " ^ which ^ " boundaries"))
  in
  (* Pick up the right number of arguments for the dimension, leaving the others for a later call to synth_app.  Then check each argument against the corresponding type in "doms", instantiated at the appropriate evaluated previous arguments, and evaluate it lazily, producing Cubes of checked terms and lazy values.  Since each argument has to be checked against a type instantiated at the *values* of the previous ones, we also store those in a hashtable as we go, forcing them only when they are used to instantiate such a type.  We thread the leftover arguments through the cube iteration in the mutable state. *)
  let eargtbl = Hashtbl.create 10 in
  let first = ref true in
  (* The position of the current face, for supplying arguments in order. *)
  let position = ref 0 in
  let [ cargs; eargs ] =
    CubeOf.pmap
      {
        map =
          (fun fa [ dom ] ->
            let loc, f, ts = !state in
            (* The type of this argument is obtained by instantiating the domain higher-dimensional type at the previous arguments. *)
            let ty =
              inst dom
                (TubeOf.build D.zero
                   (D.zero_plus (dom_sface fa))
                   {
                     build =
                       (fun fc ->
                         let etm, ety =
                           Hashtbl.find eargtbl (SFace_of (comp_sface fa (sface_of_tface fc))) in
                         { tm = force_eval_term etm; ty = Lazy.from_val ety });
                   }) in
            let ctm, etm =
              match (pface_of_sface fa, taken_args) with
              (* If we are synthesizing the implicit boundary and this is a proper face, we look up the corresponding normal value, check that it has the correct type, and read it back to get the required checked term. *)
              | `Proper pfa, Given (toploc, nk, argtyargs) ->
                  let (Plus ml) = D.plus (D.plus_right nk) in
                  let { tm = etm; ty = ety } = TubeOf.find argtyargs (pface_plus pfa nk ml) in
                  let ctm = readback_at Kinetic lctx etm (Lazy.force ety) in
                  let got, expected = (PVal (lctx, Lazy.force ety), PVal (lctx, ty)) in
                  (* If we can't yet tell whether the boundary has the right type, it is guarded by a delayed metavariable, whose value we must then use instead. *)
                  let gtm =
                    with_loc toploc (fun () ->
                        check_synthesized ~compare:equal_val
                          ~mismatch:(fun why ->
                            Unequal_synthesized_boundary { face = fa; got; expected; why })
                          ~undetermined:(fun why ->
                            Undetermined_synthesized_boundary { face = fa; got; expected; why })
                          lctx ctm (Lazy.force ety) ty toploc) in
                  if gtm == ctm then (ctm, ready (Val etm))
                  else (gtm, lazy_eval_at (Ctx.env lctx) gtm ty)
              | `Proper _, Placeholders (loc, err) | _, Insert (loc, err) ->
                  let ctm = check Kinetic lctx { value = Unif (Some err); loc } ty in
                  (ctm, lazy_eval_at (Ctx.env lctx) ctm ty)
              | _, Stream ->
                  let i = !position in
                  incr position;
                  let tm =
                    match stream_arg i (Option.is_some (is_id_sface fa)) with
                    | Some tm -> tm
                    | None ->
                        let mloc, merr = missing in
                        { value = Unif (Some merr); loc = mloc } in
                  let ctm =
                    Reporter.mortalize ~fallback:(fun () -> Term.Failed Kinetic) @@ fun () ->
                    check Kinetic lctx tm ty in
                  (ctm, lazy_eval_at (Ctx.env lctx) ctm ty)
              (* Otherwise, we pull an argument of the appropriate implicitness, check it against the correct type. *)
              | _ ->
                  let tm =
                    match ts with
                    | [] -> with_loc loc @@ fun () -> fatal not_enough
                    | (l, t, ({ value = i; loc } as impl)) :: ts ->
                        (match (is_id_sface fa, i) with
                        | Some _, `Implicit when implicit = `Explicit ->
                            fatal ?loc
                              (Unexpected_implicitness
                                 ( `Implicit,
                                   "argument",
                                   match D.compare_zero n with
                                   | Zero -> "the function-type is explicit"
                                   | Pos _ -> "expecting explicit primary " ^ which ^ " argument" ))
                        | Some _, `Explicit when implicit = `Implicit ->
                            fatal ?loc
                              (Unexpected_implicitness
                                 ( `Explicit,
                                   "argument",
                                   "the function-type is implicit, so its argument must be in braces"
                                 ))
                        | None, `Explicit ->
                            fatal ?loc
                              (Unexpected_implicitness
                                 ( `Explicit,
                                   "argument",
                                   "expecting implicit boundary " ^ which ^ " argument" ))
                        | _ -> ());
                        state := (l, locate_opt l (Synth (App (f, t, impl))), ts);
                        t in
                  let tm =
                    match tm.value with
                    | `Arg value -> { value; loc = tm.loc }
                    | `Dot -> fatal ?loc:tm.loc Invalid_nullary_application
                    | `Ellipsis | `More_ellipsis _ -> fatal ?loc:tm.loc Invalid_ellipsis_application
                    | `Face _ ->
                        fatal ?loc:tm.loc
                          (Invalid_face_argument "a face label can only supply an implicit argument")
                  in
                  (* If the argument fails to typecheck, we record it as Failed and go on.  Since it is evaluated lazily, later arguments can still be checked as long as their types, and the output type, don't depend on it. *)
                  let ctm =
                    Reporter.mortalize ~fallback:(fun () -> Term.Failed Kinetic) @@ fun () ->
                    check Kinetic lctx tm ty in
                  (ctm, lazy_eval_at (Ctx.env lctx) ctm ty) in
            (* In both cases, we store the resulting lazy value with its type in the hashtable of previous values, to use in instantiating later types. *)
            Hashtbl.add eargtbl (SFace_of fa) (etm, ty);
            first := false;
            [ ctm; choose etm ty ]);
      }
      [ doms ] (Cons (Cons Nil)) in
  ((Modal (modality, plus, cargs), eargs), !state)

and synth_app : type dom modality mode a b k n.
    ?insert:Asai.Range.t option * Code.t ->
    ?missing:Asai.Range.t option * Code.t ->
    (mode, a, b) Ctx.t ->
    (dom, modality, mode, k, n) Modality.filter_dim ->
    implicitness ->
    (mode, b, kinetic) term located ->
    (k, (dom, kinetic) value) CubeOf.t ->
    (n, mode * modality * dom) BindCube.t ->
    (D.zero, n, n, mode normal) TubeOf.t ->
    a check located ->
    (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list ->
    (mode, b, kinetic) term located
    * (mode, kinetic) value
    * a check located
    * (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list =
 fun ?insert ?missing ctx filter implicit sfn doms cods tyargs fn args ->
  let (cargs, eargs), (newloc, newfn, rest) =
    synth_arg_cube ~implicit ?insert ?missing ~not_enough:Not_enough_arguments_to_function
      ~which:"higher-dimensional application" ctx (Modality.filter_modality filter)
      (fun etm _ -> etm)
      doms (sfn.loc, fn, args) in
  (* Evaluate cod at these lazily evaluated arguments and instantiate it at the appropriate values of tyargs. *)
  let output = tyof_app_lazy cods tyargs filter eargs in
  ( {
      value = Term.App (Kinetic, sfn.value, BindCube.dim cods, filter, implicit, cargs);
      loc = newloc;
    },
    output,
    newfn,
    rest )

(* Pick up enough arguments to form a tube for instantiating a higher-dimensional type by a single direction, and return the result along with the remaining arguments not yet picked up.  *)
and synth_inst : type mode a b n.
    ?inst_done:int ->
    (mode, a, b) Ctx.t ->
    (mode, b, kinetic) term located ->
    (D.zero, n, n, mode normal) TubeOf.t ->
    a check located ->
    (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list ->
    (mode, b, kinetic) term located
    * (mode, kinetic) value
    * a check located
    * (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list =
 fun ?(inst_done = 0) ctx sfn tyargs fn args ->
  let n = TubeOf.inst tyargs in
  match D.compare_zero n with
  | Zero -> fatal (Instantiating_zero_dimensional_type (PTerm (ctx, sfn.value)))
  | Pos pn ->
      (* We take enough arguments to instatiate a type of dimension n by one. *)
      let (Is_suc (type nminusone one) ((m, msuc, k) : nminusone D.t * _ * one is_singleton)) =
        suc_pos pn in
      let tyargs1 =
        TubeOf.mmap
          { map = (fun _ [ { tm; ty = _ } ] -> tm) }
          [ TubeOf.pboundary (D.zero_plus m) msuc tyargs ] in
      let (Wrap l) = Endpoints.wrapped () in
      let doms = TubeOf.to_cube_bwv k l tyargs1 in
      let idm = Modality.id (Ctx.mode ctx) in
      (* We thread the leftover arguments through the vector iteration in a mutable reference. *)
      let state = ref (sfn.loc, fn, args) in
      (* Face labels name faces of the whole tube of instantiation arguments supplied in this application spine, so the faces in the cube for an endpoint are named by a top character for each dimension already instantiated in the spine, then that endpoint, then a face of the cube (see synth_arg_cube). *)
      let tops = String.concat "" (List.init inst_done (fun _ -> Endpoints.to_string None)) in
      let cargs, nargs =
        match Bwv.length doms with
        | Nat (Suc _) ->
            let [ cargs; nargs ] =
              Bwv.pmap
                (fun [ doms; e ] ->
                  let (Modal (Path (Zero, _), Plus_lock (Zero _, Zero), cargs), eargs), s =
                    synth_arg_cube
                      ~label_prefix:(tops ^ Endpoints.to_string (Some e))
                      ~not_enough:Not_enough_arguments_to_instantiation ~which:"instantiation" ctx
                      idm
                      (fun etm ty -> { tm = force_eval_term etm; ty = Lazy.from_val ty })
                      doms !state in
                  state := s;
                  [ (cargs : (nminusone, (mode, b, kinetic) term) CubeOf.t); eargs ])
                [ doms; Endpoints.indices l ]
                (Cons (Cons Nil)) in
            (cargs, nargs)
        | Nat Zero -> (
            (* If instantiating a nullary dimension, we expect a single . argument. *)
            match args with
            | (l, ({ value = `Dot; _ } as arg), i) :: rest ->
                state := (l, locate_opt l (Synth (App (fn, arg, i))), rest);
                (Emp, Emp)
            | (_, { value = `Arg _ | `Face _; loc }, _) :: _ ->
                fatal ?loc Expected_nullary_application
            (* An ellipsis is handled by synth_apps, which passes a dot here for each step. *)
            | (_, { value = `Ellipsis | `More_ellipsis _; _ }, _) :: _ ->
                fatal (Anomaly "ellipsis in synth_inst")
            | [] -> fatal Not_enough_arguments_to_instantiation) in
      let newloc, newfn, rest = !state in
      (* The synthesized type *of* the instantiation is itself a full instantiation of a universe, at the instantiations of the type arguments at the evaluated term arguments.  This is computed by tyof_inst. *)
      let cargs = TubeOf.of_cube_bwv m k msuc l cargs in
      let nargs = TubeOf.of_cube_bwv m k msuc l nargs in
      ( { value = Term.Inst (Kinetic, sfn.value, cargs); loc = newloc },
        tyof_inst (Ctx.mode ctx) tyargs nargs,
        newfn,
        rest )

(* If the head of an application spine doesn't fully synthesize, i.e. it is a possibly-degenerated abstraction, we inspect the arguments and ascriptions in the abstraction to see if we can get types for all the arguments.  Then we can try to synthesize the body of the abstraction, or check it if we are checking the whole application against a (non-dependent) output type. *)
and synth_or_check_apps : type mode a b.
    (mode, a, b) Ctx.t ->
    a check located ->
    (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list ->
    (mode, kinetic) value option ->
    (mode, b, kinetic) term * (mode, kinetic) value =
 fun ctx fn args ty ->
  match (fn.value, actions (Some fn)) with
  (* If we can fully synthesize a type for the function (that is, if it's a synthesizing term perhaps degenerated), we do that and then pass off to synth_apps to iterate through all the arguments. *)
  | Synth sfn, (_, Some { value = Synth _; _ }) ->
      let sfn, sty = synth Kinetic ctx { value = sfn; loc = fn.loc } in
      let stm, sty = synth_apps ctx { value = sfn; loc = fn.loc } sty fn args in
      (stm, sty)
  (* Otherwise, we try getting information from the arguments. *)
  (* A degeneracy of a placeholder has no type to apply to the arguments.  In general we can't guess one, since "refl ?g x y" and "refl ?A x y" could both make sense.  But if the user wrote the name of the degeneracy that is used for types, such as "Id ?A x y", we take them at their word that it is a degeneracy of a type.  We guess the dimension of that type from the number of explicit arguments, assuming that it is to be fully instantiated.  (If it is only partially instantiated, the user will have to give it a type.) *)
  | _, (_, None) ->
      let (Wrap arity) = Endpoints.wrapped () in
      let arity = N.to_int (Endpoints.len arity) in
      let explicit =
        List.length (List.filter (fun (_, _, (i : _ located)) -> i.value = `Explicit) args) in
      let rec depth : a check located -> int =
       fun fn ->
        match fn.value with
        | Synth (Act (_, s, x)) ->
            D.length (dom_deg s) - D.length (cod_deg s) + Option.fold ~none:0 ~some:depth x
        | _ -> 0 in
      let total = if arity > 0 && explicit mod arity = 0 then explicit / arity else 0 in
      let dim = max 0 (total - depth fn) in
      let located x = locate_opt fn.loc x in
      let app i fn = located (Synth (App (fn, located (`Arg (Unif None)), located i))) in
      (* The type of a dim-dimensional type is an instantiation of an iterated degeneracy of the universe, at placeholders. *)
      let rec iterate : 'x. int -> ('x -> 'x) -> 'x -> 'x =
       fun n f x -> if n = 0 then x else iterate (n - 1) f (f x) in
      let rec with_type : a check located -> a check located =
       fun fn ->
        match fn.value with
        | Synth (Act (str, s, None)) when is_type_deg_name str.value ->
            let act x = located (Synth (Act (str, s, Some x))) in
            let uu = iterate dim act (located (Synth (UU (Ctx.mode ctx)))) in
            (* Instantiating by one dimension from j takes a whole cube of dimension j-1 for each endpoint, all but the last argument of which are implicit. *)
            let rec inst j ty =
              if j = 0 then ty
              else
                let faces = iterate (j - 1) (fun x -> x * (arity + 1)) 1 in
                let cube ty = app `Explicit (iterate (faces - 1) (app `Implicit) ty) in
                inst (j - 1) (iterate arity cube ty) in
            act (located (Synth (Asc (located (Unif None), inst dim uu))))
        | Synth (Act (str, s, Some x)) -> located (Synth (Act (str, s, Some (with_type x))))
        | _ -> fatal (Nonsynthesizing "degeneracy of placeholder function") in
      synth_or_check_apps ctx (with_type fn) args ty
  | _, (Any_deg s, Some fn) -> (
      match D.compare_zero (cod_deg s) with
      | Zero ->
          let mode = Ctx.mode ctx in
          if not (Modal.Mode.allows_deg (Ctx.mode ctx) s) then
            fatal (Nonparametric_mode_degeneracy (string_of_deg s, mode));
          let (Maybe_locked (lctx, plus_src, cell)) =
            Ctx.maybe_lock ctx (Modalcell.parametric_locker mode) s in
          let cfn, sty = synth_lam (dom_deg s) lctx fn ctx args ty in
          let efn = eval_term (Ctx.env lctx) cfn in
          (* Finally, we still need to degenerate that function and apply it to all the arguments. *)
          synth_apps ctx
            (locate_opt fn.loc
               (Term.Act
                  ( Kinetic,
                    Term.Key { tm = cfn; cell; plus_tgt = plus_with_no_locks mode; plus_src },
                    s,
                    (`Function, `Other) )))
            (act_ty efn sty s cell) fn args
      | Pos _ -> fatal (Unimplemented "typechecking degenerated higher-dimensional redices"))

(* A helper function for synth_or_check_apps.  It uses information from ascribed abstractions, synthesizing arguments, and supplied type to synthesize a type for the head abstraction.  It *only* uses the arguments for this purpose, and ignores them if unneeded.  Thus its return value must afterwards still be applied to the arguments.  (In particular, therefore, some of the arguments may end up being synthesized twice, which is not great.) *)
and synth_lam : type mode a b c d n.
    n D.t ->
    (mode, c, d) Ctx.t ->
    c check located ->
    (mode, a, b) Ctx.t ->
    (Asai.Range.t option * a check app_arg located * [ `Implicit | `Explicit ] located) list ->
    (mode, kinetic) value option ->
    (mode, d, kinetic) term * (mode, kinetic) value =
 fun n ctx fn argctx args ty ->
  let mode = Ctx.mode ctx in
  match (fn.value, args) with
  (* If the current function synthesizes, we do that right away and return it, ignoring the rest of the arguments. *)
  | Synth sfn, _ -> synth Kinetic ctx { value = sfn; loc = fn.loc }
  (* Otherwise, if we're out of arguments, we assume we have a non-dependent function type and check the body against the overall type that must have been supplied to check against. *)
  | _, [] -> (
      match ty with
      | Some ty ->
          (* We un-act on the checking type to obtain a type for the function inside the degeneracy *)
          let uty =
            unact_ty ~err:(Unimplemented "typechecking degenerated redexes with arity 0") ty n in
          let cfn = check Kinetic ctx fn uty in
          (cfn, uty)
      | None ->
          fatal ?loc:fn.loc (Nonsynthesizing "head of application spine in synthesizing position"))
  (* If there are arguments left, and the head is an abstraction with a type ascribed to its variable, we use that type. *)
  | ( Lam
        {
          name;
          cube = { value = `Normal; _ };
          implicit = `Explicit;
          dom = Some (modality, dom);
          body;
        },
      _ :: _ ) -> (
      match Modality.of_name_tgt mode modality.value with
      | Error e -> modality_fatal "synthesizing ascribed lambda" (e :> modality_error)
      | Ok (Wrap (type dom modality) (modality : (dom, modality, mode) Modality.t)) ->
          let (Locked (plus, lctx)) = Ctx.lock ctx modality in
          (* As in synthesizing an AscLam, we check the supplied domain and extend the context. *)
          let cdom = check Kinetic lctx dom (universe (Modality.src modality) D.zero) in
          let edom = eval_term (Ctx.env lctx) cdom in
          let newctx = Ctx.ext ctx modality name.value edom in
          let xs = singleton_variables D.zero (View.hinted name.value edom) in
          (* Pull off either one explicit argument or a cube of mostly-implicit ones, of the correct dimension. *)
          let state = ref args in
          CubeOf.iter_faces n
            {
              it =
                (fun _ ->
                  match !state with
                  | [] -> fatal Not_enough_arguments_to_function
                  | _ :: xs -> state := xs);
            };
          (* Then we proceed recursively to check the body of the abstraction. *)
          let cbody, scod = synth_lam n newctx body argctx !state ty in
          let scod =
            eval_term (Ctx.env ctx)
              (pi
                 (singleton_variables D.zero (View.hinted name.value edom))
                 (Modal (modality, plus, cdom))
                 (readback_val newctx scod)) in
          (Lam (xs, D.zero, Modality.filter_zero modality, `Explicit, cbody), scod))
  (* If there are arguments left, and the head is a normal explicit abstraction (no higher abstractions are allowed), and the application is also explicit (but might be higher-dimensional, if there is a degeneracy), we try synthesizing a type from the argument. *)
  | ( Lam { name; cube = { value = `Normal; _ }; implicit = `Explicit; dom = None; body },
      (_, arg, { value = `Explicit; _ }) :: args ) -> (
      match arg.value with
      | `Arg (Synth sarg) ->
          let _, sargty = synth Kinetic argctx (locate_opt arg.loc sarg) in
          let edom =
            unact_ty ~err:(Unimplemented "typechecking degenerated redexes with arity 0") sargty n
          in
          (* In this case there cannot be a nonidentity modality, since there is nowhere for the user to specify the modality. *)
          let idm = Modality.id (Ctx.mode ctx) in
          (* Finally we can extend the context by this obtained domain. *)
          let newctx = Ctx.ext ctx idm name.value edom in
          let xs = singleton_variables D.zero (View.hinted name.value edom) in
          (* Then we proceed again recursively to check the body of the abstraction. *)
          let cbody, scod = synth_lam n newctx body argctx args ty in
          let cdom = readback_val ctx edom in
          let scod =
            eval_term (Ctx.env ctx)
              (pi
                 (singleton_variables D.zero (View.hinted name.value edom))
                 (Modal (idm, plus_no_lock mode, cdom))
                 (readback_val newctx scod)) in
          (Lam (xs, D.zero, Modality.filter_zero idm, `Explicit, cbody), scod)
      | `Dot -> fatal ?loc:arg.loc Invalid_nullary_application
      | `Ellipsis | `More_ellipsis _ -> fatal ?loc:arg.loc Invalid_ellipsis_application
      | `Arg _ ->
          let extra_remarks = [ Asai.Diagnostic.loctext ?loc:arg.loc "argument" ] in
          fatal ?loc:fn.loc ~extra_remarks
            (Nonsynthesizing "head of application spine and corresponding argument")
      (* A labelled argument is always implicit. *)
      | `Face _ -> fatal (Anomaly "explicit labelled argument"))
  | _ ->
      fatal ?loc:fn.loc (Nonsynthesizing "head of higher-dimensional or implicit application spine")

(* The position of a face, given by its label, in a list of faces. *)
and face_position : type k. k D.t -> k sface_of list -> string located -> int option =
 fun k faces label ->
  let key : k sface_of option =
    match sface_of_string label.value with
    | Some (Any_sface fa) -> (
        match D.compare (cod_sface fa) k with
        | Eq -> Some (SFace_of fa)
        | Neq -> None)
    | None -> None in
  let rec find i = function
    | [] -> None
    | f :: fs -> if Some f = key then Some i else find (i + 1) fs in
  find 0 faces

(* Check a list of terms against the domain types specified in an iterated pi-type, evaluating the latter in a supplied environment and in the context of the previously checked terms, and instantiating them at values given in a vector of tubes.  Returns the resulting output value of the iterated pi-type, and a list of the checked term cubes with their boundaries.  This is used to check constructor applications; see its description in context of the call to it above during typechecking of a constructor.

   It may seem that this could be unified with synth_apps, since we in both cases we have the type of an iterated function and we're checking a list of arguments against its domain types to synthesize an output type.  This would be true if all functions and constructors were zero-dimensional; but in the higher-dimensional case the boundary arguments to a constructor are taken from the type it's being checked against rather than from supplied arguments or their synthesized types, and this process is different enough that forcing them into the same function isn't worth it. *)
and check_at_pi : type mode n a c e.
    Constr.t located ->
    (mode, a, e) Ctx.t ->
    n D.t ->
    (* The constructor's function-type, applied to the arguments checked so far. *)
    (mode, kinetic) value ->
    (* The implicitness of the remaining arguments of the constructor, read off its stored function-type, used only for counting the missing explicit arguments in an error message. *)
    implicitness list ->
    (* The arguments to check.  Each cube of arguments of the constructor, which has one face for each face of the dimension (as modally filtered), takes its faces from them in order, as in a function application (see synth_arg_cube): braced arguments supply the faces of an implicit cube, or the boundary faces of an explicit one, whose top face is its explicit primary argument, and they can be labelled by the faces they supply.  The boundary faces are determined by the type, so supplying them is only documentation.  The top face of an implicit cube that isn't supplied is a placeholder; thus the implicit arguments are inserted wherever they are missing, including at the end, since a constructor is always fully applied. *)
    (a check Raw.constr_arg located * [ `Explicit | `Implicit ] located) list ->
    (* The arguments of the lower-dimensional versions of the constructor in the boundary of the type, one tube for each argument. *)
    ((D.zero, n, n, (mode, kinetic) modal_value) TubeOf.t, c) Vec.t ->
    (mode, kinetic) value * ((n, mode, e, kinetic) any_modal_term_cube * implicitness) list =
 fun c ctx n fnty implicits tms tyargs ->
  match (tyargs, implicits) with
  | [], _ -> (
      match tms with
      | [] -> (fnty, [])
      | _ :: _ ->
          let extra = List.length (List.filter (fun (_, i) -> i.value = `Explicit) tms) in
          fatal (Wrong_number_of_arguments_to_constructor (c.value, max extra 1)))
  | tyargs :: tyargs_rest, implicits ->
      (* The constructor's function-type value must be a pi-type.  Its domain cube contains the argument type of the constructor already evaluated at the parameters and the previously checked argument values (at all the faces of the modally filtered dimension k of the ambient dimension n); we instantiate its top at the corresponding arguments of the lower-dimensional versions of the constructor, check the user-supplied argument value against it in the modally locked context, and continue with the codomain applied to the checked argument cube. *)
      let (Viewed_pi { x; filter; implicit; doms; cods }) = view_pi "check_at_pi" n fnty in
      let implicits_rest =
        match implicits with
        | _ :: rest -> rest
        | [] -> [] in
      let modality = Modality.filter_modality filter in
      let (Locked (eplus, lctx)) = Ctx.lock ctx modality in
      let tyarg = modal_boundary_tube "check_at_pi" n filter doms tyargs in
      let k = TubeOf.inst tyarg in
      (* The arguments are consumed from a mutable state as the faces are visited in order. *)
      let args = ref tms in
      let consume () =
        match !args with
        | _ :: rest -> args := rest
        | [] -> fatal (Anomaly "no constructor argument to consume") in
      (* The faces of the cube, in order: the boundary faces in the order of the tube traversal below, followed by the top. *)
      let faces =
        lazy
          (let faces = ref [] in
           TubeOf.miter
             { it = (fun fa [ _ ] -> faces := SFace_of (sface_of_tface fa) :: !faces) }
             [ tyarg ];
           List.rev (SFace_of (id_sface k) :: !faces)) in
      let face_index (label : string located) : int =
        match face_position k (Lazy.force faces) label with
        | Some i -> i
        | None ->
            fatal ?loc:label.loc
              (Invalid_face_argument ("no face " ^ label.value ^ " in this cube of arguments"))
      in
      let order_error (label : string located) =
        fatal ?loc:label.loc
          (Invalid_face_argument
             ("face "
             ^ label.value
             ^ " is out of order or repeated: faces must be given in order, and a dot starts the next cube"
             )) in
      let cname = Constr.to_string c.value in
      (* Whether the arguments of the current cube have ended, so that the remaining faces are not supplied. *)
      let ended = ref false in
      (* The argument supplying the face at a given position, if any. *)
      let stream_arg (i : int) (is_top : bool) : a check located option =
        if !ended && not (implicit = `Explicit && is_top) then None
        else
          match (implicit, is_top, !args) with
          (* The primary argument of an explicit cube. *)
          | `Explicit, true, ({ value = `Arg t; loc }, { value = `Explicit; _ }) :: _ ->
              consume ();
              Some { value = t; loc }
          | `Explicit, true, ({ value = `Face (label, _); _ }, _) :: _ ->
              if face_index label < i then order_error label
              else
                fatal ?loc:label.loc
                  (Invalid_face_argument
                     ("the primary argument of an explicit argument of a constructor can't be labelled: "
                     ^ label.value))
          | `Explicit, true, ({ loc; _ }, { value = `Implicit; _ }) :: _ ->
              fatal ?loc
                (Unexpected_implicitness
                   ( `Implicit,
                     "argument",
                     "expecting explicit primary argument of constructor " ^ cname ))
          | `Explicit, _, ({ value = `Dot; loc }, _) :: _ ->
              fatal ?loc
                (Invalid_face_argument
                   "a dot can't supply the primary argument of an explicit argument of a constructor")
          | `Explicit, true, _ ->
              let missing = List.length (List.filter (fun i -> i = `Explicit) implicits) in
              fatal (Wrong_number_of_arguments_to_constructor (c.value, -max missing 1))
          (* A face supplied in braces, either the next one or labelled. *)
          | _, _, ({ value = `Arg t; loc }, { value = `Implicit; _ }) :: _ ->
              consume ();
              Some { value = t; loc }
          | _, _, ({ value = `Face (label, t); loc }, _) :: _ ->
              let j = face_index label in
              if j = i then (
                consume ();
                Some { value = t; loc })
              else if j > i then None
              else order_error label
          (* A dot ends an implicit cube, and is consumed. *)
          | `Implicit, _, ({ value = `Dot; _ }, _) :: _ ->
              consume ();
              ended := true;
              None
          (* Anything else ends the cube, or the boundary of an explicit cube, without being consumed. *)
          | _, _, _ ->
              ended := true;
              None in
      let position = ref 0 in
      let ctms =
        TubeOf.mmap
          {
            map =
              (fun fa [ t ] ->
                let i = !position in
                incr position;
                (match stream_arg i false with
                | None -> ()
                | Some utm ->
                    (* Since the checked term doesn't use the supplied boundary (see below), if it is wrong we can just go on. *)
                    Reporter.mortalize ~fallback:(fun () -> ()) @@ fun () ->
                    let uty = Lazy.force t.ty in
                    let uctm = check Kinetic lctx utm uty in
                    let uetm = eval_term (Ctx.env lctx) uctm in
                    let face = sface_of_tface fa in
                    let got, expected =
                      (PNormal (lctx, { tm = uetm; ty = t.ty }), PNormal (lctx, t)) in
                    validate ?loc:utm.loc
                      (fun () -> equal_at lctx uetm t.tm uty)
                      ~mismatch:(fun why -> Unequal_boundary_argument { face; got; expected; why })
                      ~undetermined:(fun why ->
                        Undetermined_boundary_argument { face; got; expected; why }));
                (* Either way, the checked term keeps the boundary read back from the type, so that supplying it as documentation can't change the elaborated term. *)
                readback_nf lctx t);
          }
          [ tyarg ] in
      let tm =
        match stream_arg !position true with
        | Some tm -> tm
        | None ->
            {
              value =
                Unif
                  (Some
                     (Undetermined_implicit_argument
                        (option_of_binder_name (top_variable x), PString (cname ^ "."))));
              loc = c.loc;
            } in
      let ity = inst (CubeOf.find_top doms) tyarg in
      (* If the argument fails to typecheck, we record it as Failed and go on, so that later arguments can still be checked if their types don't depend on it. *)
      let ctm =
        Reporter.mortalize ~fallback:(fun () -> Term.Failed Kinetic) @@ fun () ->
        check Kinetic lctx tm ity in
      (* We evaluate the checked argument lazily, since often it isn't needed (e.g. if the codomain is non-dependent), and evaluating it eagerly makes checking deeply nested constructor applications such as large numerals quadratic.  This also means that a Failed argument only causes a dependent error if its value is actually inspected. *)
      let etm = lazy_eval_at (Ctx.env lctx) ctm ity in
      let argcube =
        TubeOf.plus_cube
          (TubeOf.mmap { map = (fun _ [ t ] -> ready (Val t.tm)) } [ tyarg ])
          (CubeOf.singleton etm) in
      let (BindFam b) = BindCube.find_top cods in
      let (Val cod) = apply_binder_lazy b filter argcube in
      let out, newargs = check_at_pi c ctx n cod implicits_rest !args tyargs_rest in
      ( out,
        (Modal (filter, eplus, TubeOf.plus_cube ctms (CubeOf.singleton ctm)), implicit) :: newargs
      )

(* Given a context and a raw telescope, we can check it to produce a checked telescope, a new context extended by that telescope, and a function for extending other contexts by that telescope.  The previous entry is given in case the first one shares its type.  A type in the telescope that fails to typecheck is recorded as Failed, and its variable is bound in the context as a free variable whose type is a failed type, so that later types in the telescope that need to inspect it fail silently while the others can still be checked.  Since its failed variables are still free variables, the resulting context can also be used for checking terms that are to be abstracted over the telescope. *)
and check_tel : type mode a b c ac.
    (mode, a, b) Ctx.t ->
    ?prev:(mode, b) tel_prev ->
    (a, c, ac) Raw.tel ->
    (mode, a, b, c, ac) checked_tel =
 fun ctx ?prev tel ->
  match tel with
  | Emp -> Checked_tel (Emp, ctx)
  | Ext (x, implicit, modality, ty, tys) -> (
      match Modality.of_name_tgt (Ctx.mode ctx) modality.value with
      | Error e -> modality_fatal "checking a telescope" (e :> modality_error)
      | Ok (Wrap modality) ->
          if not (Modality.tangible modality) then fatal (Intangible_modality modality);
          let (Locked (plus, lctx)) = Ctx.lock ctx modality in
          (* The type is recorded as Failed if it fails to typecheck, or if it typechecks with a failed part that evaluating it needs to inspect right away. *)
          let cty, ety =
            Reporter.mortalize ~fallback:(fun () ->
                (Term.Failed Kinetic, failed_type (Modality.src modality)))
            @@ fun () ->
            let cty = check Kinetic lctx ty (universe (Modality.src modality) D.zero) in
            (cty, eval_term (Ctx.env lctx) cty) in
          check_tel_ext ctx (Tel_prev (implicit, modality, plus, cty, ety)) x tys)
  | Same (x, tys) -> (
      match prev with
      | Some prev -> check_tel_ext ctx prev x tys
      | None -> fatal (Anomaly "Same at the start of a telescope"))

(* Extend the context by a variable of an already-checked type, and go on checking the rest of the telescope.  If the next entry shares that type, its checked type is the weakening of this one behind the lock, while its evaluated type is the same.  If the type failed, the variable has a failed type, which any later ones that share it share too. *)
and check_tel_ext : type mode a b c ac.
    (mode, a, b) Ctx.t ->
    (mode, b) tel_prev ->
    string option ->
    (a N.suc, c, ac) Raw.tel ->
    (mode, a, b, c Fwn.suc, ac) checked_tel =
 fun ctx (Tel_prev (implicit, modality, plus, cty, ety)) x tys ->
  let _, newnfs = dom_vars ctx modality (CubeOf.singleton ety) in
  let newctx = Ctx.cube_vis ctx (Modality.filter_zero modality) x newnfs in
  let next =
    match tys with
    | Same _ ->
        let (Locked (newplus, _)) = Ctx.lock newctx modality in
        let plus_tgt =
          plus_with_locks_of_dim_plus_lock D.zero (Modality.filter_zero modality) newplus in
        Some (Tel_prev (implicit, modality, newplus, weaken_gen plus cty plus_tgt, ety))
    | _ -> None in
  let (Checked_tel (ctys, ctx)) = check_tel newctx ?prev:next tys in
  Checked_tel (Ext (x, implicit, Modal (modality, plus, cty), ctys), ctx)

(* We also need to be able to synthesize a mode for a definition.  In theory we could incorporate this into 'synth' to avoid multiple traversals, but the attempt proved very complicated, and not much of the term should need to be traversed to find its mode.  You might think we should do this in a "context" of raw variables with possibly-known modes so we can look up the modes of variables, but in practice that's not useful: whenever a variable is introduced, if we *know* its mode, then we can immediately deduce the mode of the whole term anyway. *)
let rec synth_mode : type a. a check located -> Modal.Mode.wrapped option =
 fun tm ->
  (* If there is a unique mode in the current theory, we can just return that. *)
  match Modal.Mode.unique () with
  | Some mode -> Some mode
  | None -> (
      match tm.value with
      (* The body of a lambda always has the same mode as the lambda itself, if we can tell that.  If that fails, then if the variable is ascribed we can use that. *)
      | Lam { body; dom; _ } -> (
          match synth_mode body with
          | Some mode -> Some mode
          | None -> (
              match dom with
              | Some (modality, dom) -> (
                  match synth_mode dom with
                  | Some (Wrap dmode) -> (
                      match Modality.of_name_src modality.value dmode with
                      | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
                      | Error _ -> None)
                  | None -> None)
              | None -> None))
      (* We can't tell the mode of a struct from its terms, since they could be modally annotated, and the information about those annotations is contained in the record type it checks against. *)
      | Struct (_, _) -> None
      (* We can't tell the mode of a constructor from those of its arguments, since it might have modal arguments, and that information is contained in the datatype it checks against. *)
      | Constr (_, _) | Numeral _ | Empty_co_match -> None
      (* In principle, we could synthesize the mode of a datatype as soon as it has some constructor with an argument, perhaps modally annotated.  However, this seems unlikely to be very useful, so we punt for now, and similarly for other canonical types.  *)
      | Data _ | Codata _ | Record _ | SelfRecord _ -> None
      | Refute (_, _) -> None
      | Hole _ -> None
      | Unif _ -> None
      | Realize _ -> None
      | Embed _ -> .
      | First _ -> None
      | Oracle _ -> None
      | Weaken (x, Eq) -> synth_mode (locate_opt tm.loc x)
      | Synth (Var (_, _)) -> None
      (* Each constant stores its mode. *)
      | Synth (Const name) ->
          let (Definition { mode; _ }) = Global.find_const name in
          Some (Wrap mode)
      (* A field projection's mode is the mode of the term being projected, unless there is a modal locking annotation, in which case it is the target of that modality (the annotation names the left adjoint, whose source is the term's mode and whose target is the projection's mode). *)
      | Synth (Field (x, _, None)) -> synth_mode (locate_opt tm.loc (Synth x.value))
      | Synth (Field (x, _, Some lock)) -> (
          match synth_mode (locate_opt tm.loc (Synth x.value)) with
          | Some (Wrap xmode) -> (
              match Modality.of_name_src lock.value xmode with
              | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
              | Error _ -> None)
          | None -> None)
      (* Key operations are not yet implemented, so we can't synthesize their mode. *)
      | Synth (Key (_, _)) -> None
      | Synth (Pi (_, _, modality, dom, cod)) -> (
          match synth_mode cod with
          | Some mode -> Some mode
          | None -> (
              match synth_mode dom with
              | Some (Wrap dmode) -> (
                  match Modality.of_name_src modality.value dmode with
                  | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
                  | Error _ -> None)
              | None -> None))
      | Synth (HigherPi (_, _, modality, dom, cod)) -> (
          match synth_mode (locate_opt cod.loc (Synth cod.value)) with
          | Some mode -> Some mode
          | None -> (
              match synth_mode (locate_opt dom.loc (Synth dom.value)) with
              | Some (Wrap dmode) -> (
                  match Modality.of_name_src modality.value dmode with
                  | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
                  | Error _ -> None)
              | None -> None))
      | Synth (InstHigherPi (_, doms, cod)) -> (
          match synth_mode cod with
          | Some mode -> Some mode
          | None -> synth_mode_tel doms)
      (* The mode of an application is always the mode of the function *)
      | Synth (App (fn, _, _)) -> synth_mode fn
      | Synth (Asc (tm, ty)) -> (
          match synth_mode ty with
          | Some mode -> Some mode
          | None -> synth_mode tm)
      | Synth (AscLam (_, _, modality, dom, body)) -> (
          match synth_mode (locate_opt body.loc (Synth body.value)) with
          | Some mode -> Some mode
          | None -> (
              match synth_mode dom with
              | Some (Wrap dmode) -> (
                  match Modality.of_name_src modality.value dmode with
                  | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
                  | Error _ -> None)
              | None -> None))
      | Synth (UU mode) -> Some (Wrap mode)
      | Synth (Let (_, _, _, body)) -> synth_mode body
      | Synth (Letrec (_, _, body)) -> synth_mode body
      | Synth (Letonly (_, _, body)) -> synth_mode (locate_opt body.loc (Synth body.value))
      | Synth (Act (_, _, Some ({ value = Synth _; _ } as x))) -> synth_mode x
      | Synth (Act (_, _, Some x)) -> (
          match synth_mode x with
          | Some mode -> Some mode
          | None ->
              (* We report this error here so it's the correct one; otherwise we'd get "can't synthesize a mode" which is misleading. *)
              fatal ?loc:tm.loc (Nonsynthesizing "argument of degeneracy"))
      | Synth (Act (_, _, None)) -> None
      (* The mode of a match is the mode of any of its branches. *)
      | Synth (Match { branches; _ }) ->
          Bwd.fold_right
            (fun (_, Branch (_, _, body)) acc ->
              match acc with
              | Some mode -> Some mode
              | None -> synth_mode body)
            branches None
      | Synth (Fail _) -> None
      | Synth (SFirst (_, _)) -> None
      | Synth (Calc (_, _)) -> None)

and synth_mode_tel : type a b ab. (a, b, ab) Raw.tel -> Modal.Mode.wrapped option = function
  | Emp -> None
  | Same (_, tel) -> synth_mode_tel tel
  | Ext (_, _, modality, ty, tel) -> (
      match synth_mode ty with
      | Some (Wrap dmode) -> (
          match Modality.of_name_src modality.value dmode with
          | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
          | Error _ -> None)
      | None -> synth_mode_tel tel)

(* Construct the raw term that expands a unification metavariable (see Unify), with placeholders for the unknown parts. *)
let rec raw_of_expansion : type a.
    Asai.Range.t option -> Code.t -> Unify.expansion list -> a check located =
 fun loc err shape ->
  let unif = locate_opt loc (Unif (Some err)) in
  match shape with
  | [] -> unif
  | Abs (name, cube, implicit) :: rest ->
      locate_opt loc
        (Lam
           {
             name = locate_opt loc name;
             cube = locate_opt loc (if cube then `Cube (ref None) else `Normal);
             implicit;
             dom = None;
             body = raw_of_expansion loc err rest;
           })
  | Perm fa :: rest ->
      locate_opt loc (Synth (Act (locate_opt loc "sym", fa, Some (raw_of_expansion loc err rest))))
  | Constructor (c, arity) :: _ ->
      let args =
        List.init arity (fun _ -> (locate_opt loc (`Arg unif.value), locate_opt loc `Explicit))
      in
      locate_opt loc (Constr (locate_opt loc c, args))
  | Tuple (fields, fld) :: rest ->
      let component f =
        ( Some (f, []),
          (locate_opt loc `Normal, if f = fld then raw_of_expansion loc err rest else unif) ) in
      locate_opt loc (Struct (Eta, Bwd.of_list (List.map component fields)))

(* Install the unification algorithm into the equality checker. *)
let () =
  Unify.install
    {
      expand =
        (fun ctx ty meta shape ->
          let loc, err = Global.unif_error meta in
          check Kinetic ctx (raw_of_expansion loc err shape) ty);
    }
