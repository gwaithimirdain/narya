open Bwd
open Util
open Modal
open Perhaps
open Tbwd
open Reporter

(* Allow things in Term to be referred to both qualified and unqualified *)
module Outer_term = Term
open Term
module Term = Outer_term

(* *)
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
  | Canonical (_, Pi { x; filter; doms; cods }, _, tyargs) -> (
      let modality = Modality.filter_modality filter in
      (* In practice, these dimensions will always be zero also if the function succeeds, otherwise the eventual output would have to be higher-dimensional too.  But it doesn't hurt to be more general, and will require less change if we eventually implement higher-dimensional datatypes. *)
      match (D.compare (TubeOf.inst tyargs) (BindCube.dim cods), Modality.compare_id modality) with
      | Eq, Eq ->
          let newargs, newnfs = dom_vars ctx modality doms in
          let output = tyof_app cods tyargs filter newargs in
          let (Any_ctx newctx) = Ctx.variables_vis ctx modality x newnfs in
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
          ('left, mode, window, dom, 'lw) plus_lock * (dom, 'lw, kinetic) term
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
   fun (Ftm (left_plus, dom)) cod ->
    ( Pi
        {
          x = singleton_variables D.zero (`Anon no_hints);
          filter;
          doms = Modal (window, left_plus, CubeOf.singleton dom);
          cods = CodCube.singleton (Cod (filter, cod));
        },
      Ftm (left_plus, dom) ) in
  let builder : type left n m.
      n variables ->
      (n, dom Binding.t) CubeOf.t ->
      (m, n) sface ->
      left C.t ->
      (left, m, b) MC.fwrap_left =
   fun x newnfs fa (Any_ctx ctx) ->
    let (Locked (plus_window, wctx)) = Ctx.lock ctx window in
    let v = CubeOf.find newnfs fa in
    let cv = readback_val wctx (Lazy.force (Binding.value v).ty) in
    let name =
      match find_variable fa x with
      | `Named _ as x -> x
      | `Anon _ -> `Anon (View.hints_of_ty (Lazy.force (Binding.value v).ty)) in
    let (Any_ctx newctx) =
      (* TODO: In the case of a cube variable, should we be annotating the variable names by their face somehow?  *)
      Ctx.variables_vis ctx window (singleton_variables D.zero name) (CubeOf.singleton v) in
    Fwrap (Ftm (plus_window, cv), Any_ctx newctx) in
  (* We start by inspecting the type of the family passed. *)
  match view_type ty "motive_of_family" with
  | Canonical (_, Pi { x; filter = ffilter; doms; cods }, ins, tyargs) -> (
      (* The type family itself must be non-modal (any modal window is carried separately). *)
      match Modality.compare_id (Modality.filter_modality ffilter) with
      | Neq -> fatal (Anomaly "modal family in motive_of_family")
      | Eq ->
          let Eq = eq_of_ins_zero ins in
          let newvars, newnfs = dom_vars ctx window doms in
          (* We extend the context, not by the cube of types of newnfs, but by its elements one at a time as singletons.  This is because we want eventually to construct a 0-dimensional pi-type.  As we go, we also read back these types and store them to later take the pi-type over.  Since they are all in different contexts, and we need to keep track of the type-indexed checked length of those contexts to ensure the later pis are well-typed, we use an indexed cube indexed over Tctxs. *)
          let (Wrap (newdoms, Any_ctx newctx)) =
            MC.build_left (CubeOf.dim newnfs)
              { build = (fun fa ctx -> builder x newnfs fa ctx) }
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
          { build = (fun fa ctx -> builder (singleton_variables m (`Anon no_hints)) newnfs fa ctx) }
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
    * (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list =
 fun tm ->
  let rec spine tm args =
    match tm.value with
    | Synth (App (fn, arg, impl)) -> spine fn ((tm.loc, arg, impl) :: args)
    | _ -> (tm, args) in
  spine tm []

(* Pull all the actions off of a term, outermost first. *)
let rec actions : type a. a check located option -> deg_spec list * a check located option =
 fun tm ->
  match tm with
  | Some { value = Synth (Act (_, s, tm)); _ } ->
      let ss, tm = actions tm in
      (s :: ss, tm)
  | _ -> ([], tm)

(* Interpret and compose the actions pulled off of a zero-dimensional term.  Each is interpreted on the dimension of the result of the ones inside it. *)
let compose_actions : deg_spec list -> any_deg option =
 fun ss ->
  List.fold_right
    (fun s acc ->
      match acc with
      | None -> None
      | Some (Any_deg s') -> (
          match deg_of_spec_cod s (dom_deg s') with
          | Resolved (Any_deg s) ->
              let (DegExt (_, _, ss')) = comp_deg_extending s' s in
              Some (Any_deg ss')
          | Unsatisfied _ -> None))
    ss
    (Some (Any_deg (id_deg D.zero)))

(* Interpret a degeneracy written by the user that acts on a term of dimension n. *)
let deg_of_spec_arg : type n. string -> deg_spec -> n D.t -> any_deg =
 fun name spec n ->
  match deg_of_spec_cod spec n with
  | Resolved s -> s
  | Unsatisfied needed -> fatal (Low_dimensional_argument_of_degeneracy { name; needed; got = n })

(* Interpret a degeneracy written by the user that is checked against a type of dimension n. *)
let deg_of_spec_ty : type n. string -> deg_spec -> n D.t -> (any_deg, Code.t) Result.t =
 fun name spec n ->
  match deg_of_spec_dom spec n with
  | Resolved s -> Ok s
  | Unsatisfied needed -> Error (Low_dimensional_type_of_degeneracy { name; needed; got = n })

(* Temporarily define a given head (constant or meta) to be a given value, in executing a callback.  If some parts of that value failed to typecheck, they are represented by Failed terms, so that anything that needs to inspect them fails silently, but the other parts can still be used. *)
let run_with_definition : type mode a c.
    (mode, a) potential_head -> (mode, a, potential) term -> (unit -> c) -> c =
 fun head tm f ->
  match head with
  (* We ignore the substituted dimension of the head, since this is really setting the *global* definition, which is not substituted. *)
  | Constant (c, mode, _) -> Global.with_definition c mode (`Defined tm) f
  | Meta (m, _) -> Global.with_meta_definition m tm f

(* Entering the component of a modal field moves the status from a context b to its lock by the right adjoint g of the field's adjunction, where the spine inside the new modal field projection lives behind a further lock by the left adjoint f.  So the head and spine so far, which live in b, have to be transported to b locked by gf, along the substitution associated to the adjunction unit 1 ⇒ gf.  (For an ordinary field the unit is an identity and this is a no-op.) *)
let key_potential : type hm a mode any f g gmode.
    (mode, f, g, gmode) Modalcell.adjunction ->
    (hm, a) potential_head ->
    (hm, mode, any, live, kinetic) apps ->
    (hm, a) potential_head * (hm, mode, any, live, kinetic) apps =
 fun (Adjunction { unit; _ }) head args ->
  if Modalcell.is_id unit then (head, args)
  else
    let _, Wrap hcell, args = Act.act_apps args (id_deg D.zero) unit in
    let head : (hm, a) potential_head =
      match head with
      | Constant _ -> head
      | Meta (meta, env) -> Meta (meta, prekey_env env hcell) in
    (head, args)

(* A "checkable branch" stores all the information about a branch in a match, both that coming from what the user wrote in the match and what is stored as properties of the datatype.  The constructor's argument types and output are stored together as its function-type "ty" (as in a Value.dataconstr); the argument variables are introduced, and the type indices of this branch read off, by ext_pi at typechecking time.  *)
type (_, _, _) checkable_branch =
  | Checkable_branch : {
      xs : ('a, 'c, 'ac) Patternvars.t;
      (* If the body is None, that means the user omitted this branch.  (That might be ok, if it can be refuted by a pattern variable belonging to an empty type.) *)
      body : 'ac check located option;
      (* If the constructor is higher-dimensional, it has one branch for each partial bijection. *)
      pbij : ('m, 's, 'i, 'r) pbij;
      env : ('mode, 'm, 'b) env;
      raising : ('i, 'b, 'ib, 'mode) raising;
      ty : ('mode, 'ib, kinetic) term;
    }
      -> ('mode, 'a, 'm) checkable_branch

(* A match other than a variable match treats only ordinary constructors, whose branches have only one possible partial bijection. *)
type (_, _, _) ordinary_branch =
  | Ordinary_branch : {
      xs : ('a, 'c, 'ac) Patternvars.t;
      body : 'ac check located option;
      env : ('mode, 'm, 'b) env;
      ty : ('mode, 'b, kinetic) term;
    }
      -> ('mode, 'a, 'm) ordinary_branch

let ordinary_branch : type mode a m. (mode, a, m) checkable_branch -> (mode, a, m) ordinary_branch =
  function
  | Checkable_branch { xs; body; env; raising = Unraised; ty; pbij = _ } ->
      Ordinary_branch { xs; body; env; ty }
  | Checkable_branch { raising = Raised _; _ } ->
      fatal (Anomaly "higher constructor in non-variable match")

(* Add an ordinary branch to a match. *)
let add_ordinary_branch : type mode a n.
    Constr.t ->
    n D.t ->
    (n, D.zero, mode * a) BranchFam.t ->
    (mode, a, n) branches Constr.Map.t ->
    (mode, a, n) branches Constr.Map.t =
 fun constr n br branches -> add_branch constr (pbij_of_ins (ins_zero n)) br branches

(* Whether a datatype has any higher constructors. *)
let has_higher_constructors : type mode m. (Constr.t, (mode, m) Value.dataconstr) Abwd.t -> bool =
 fun constrs ->
  Bwd.exists
    (fun (_, Value.Dataconstr { intrinsic; _ }) ->
      match D.compare_zero intrinsic with
      | Zero -> false
      | Pos _ -> true)
    constrs

(* A "synthable branch" is similar, but records the fact that the user gave a synthesizing term.  *)
type (_, _, _) synthable_branch =
  | Synthable_branch : {
      xs : ('a, 'c, 'ac) Patternvars.t;
      body : 'ac synth located;
      env : ('mode, 'm, 'b) env;
      ty : ('mode, 'b, kinetic) term;
    }
      -> ('mode, 'a, 'm) synthable_branch

(* Each argument of a constructor binds a cube of variables in a match, whose dimension is that of the match filtered by the modality of the argument, but not by the window modality (as in Domvars.ext_pi).  We record the number of faces of that cube, reading it off the constructor's stored function-type. *)
let rec pattern_faces : type mode m a. m D.t -> (mode, a, kinetic) term -> int list =
 fun m ty ->
  match ty with
  | Pi { x = _; filter; doms = Modal (annotation, _, _); cods } -> (
      match D.compare_zero (CodCube.dim cods) with
      (* Only the readback of a higher-dimensionally degenerated datatype, which is for display, stores a higher-dimensional function-type as the type of a constructor. *)
      | Pos _ -> fatal (Anomaly "higher-dimensional function-type of a constructor in a match")
      | Zero ->
          let Eq = Modality.filter_uniq filter (Modality.filter_zero annotation) in
          let (Cod (cfilter, cod)) = CodCube.find_top cods in
          let Eq = Modality.filter_uniq cfilter (Modality.filter_zero annotation) in
          let (Has_filter f) = Modality.filter annotation m in
          let faces = ref 0 in
          CubeOf.iter_faces (Modality.filtered m f) { it = (fun _ -> incr faces) };
          !faces :: pattern_faces m cod)
  | _ -> []

(* In a higher-dimensional match with the non-cube abstraction ↦, an argument whose cube of variables has only one face (because it is modally filtered down to dimension zero) is named face by face by a single variable, so it is not a cube variable. *)
let rec single_face_boundaries : type a c ac.
    int list -> (a, c, ac) Patternvars.t -> (a, c, ac) Patternvars.t =
 fun faces xs ->
  match (faces, xs) with
  | 1 :: faces, Cube x :: xs -> Boundary [ locate_opt None x ] :: single_face_boundaries faces xs
  | _ :: faces, x :: xs -> x :: single_face_boundaries faces xs
  | [], _ | _, [] -> xs

(* Interpret the suffix of a constructor supplied by the user as an insertion of its intrinsic dimension i into the dimension n of the datatype.  As with higher fields, if both of these are one-dimensional then the suffix can be omitted. *)
let insertion_of_suffix : type n i. n D.t -> i D.t -> string list -> n ins_of option =
 fun n i suffix ->
  match (D.compare_zero i, suffix) with
  | Zero, [] -> Some (Ins_of (ins_zero n))
  | Zero, _ :: _ -> None
  | Pos _, _ -> (
      let ints =
        match (suffix, singleton_of_dim n, singleton_of_dim i) with
        | [], Some _, Some _ -> Some [ 1 ]
        | [], _, _ -> None
        | _ :: _, _, _ ->
            List.fold_right
              (fun x xs ->
                match (int_of_string_opt x, xs) with
                | Some x, Some xs -> Some (x :: xs)
                | _ -> None)
              suffix (Some []) in
      match Option.bind ints (ins_of_ints n) with
      | Some (Ins_of ins) -> (
          match D.compare (cod_right_ins ins) i with
          | Eq -> Some (Ins_of ins)
          | Neq -> None)
      | None -> None)

(* For now, we don't allow matching on a version of a datatype with higher constructors that is degenerated in the HOTT direction.  Its elements include, for instance, reflexivities of all its points, but if there were independent branches for those and for the higher constructors then we could distinguish between them, contradicting univalence and path induction.  We also don't yet implement matches on such datatypes inside a nontrivial window. *)
let check_higher_match : type hmode dom window mode m n.
    (hmode, kinetic) head ->
    n D.t ->
    (dom, window, mode) Modality.t ->
    (Constr.t, (dom, m) Value.dataconstr) Abwd.t ->
    unit =
 fun head dim window constrs ->
  if has_higher_constructors constrs then (
    (match (Hott.occurs dim, Endpoints.hott ()) with
    | true, Some _ -> fatal (Matching_on_higher_datatype_in_hott_direction (phead head, dim))
    | _ -> ());
    match Modality.compare_id window with
    | Eq -> ()
    | Neq -> fatal (Unimplemented "modal matches on datatypes with higher constructors"))

(* One of the branches that a match ought to have, as determined by the constructors of the datatype. *)
type (_, _) expected_branch =
  | Expected_branch :
      ('m, 's, 'i, 'r) pbij * ('mode, 'm) Value.dataconstr
      -> ('mode, 'm) expected_branch

let constr_of_label ((c, _) : Constr.label) : Constr.t = c

(* This preprocesssing step pairs each user-provided branch with the corresponding constructor information from the datatype.  Curiously, the only mode parameter that appears here is the *source* of the window modality, i.e. the mode at which the datatype and discriminee live. *)
let merge_branches : type hmode dom a m.
    (hmode, kinetic) head ->
    m D.t ->
    (Constr.label, a branch) Abwd.t ->
    (Constr.t, (dom, m) Value.dataconstr) Abwd.t ->
    (Constr.t * (dom, a, m) checkable_branch) list =
 fun head dim user_branches data_constrs ->
  (* First we list all the branches that there should be: one for each constructor and partial bijection from the dimension of the match to its intrinsic dimension. *)
  let expected =
    Bwd.fold_left
      (fun (expected : (Constr.label, (dom, m) expected_branch) Abwd.t)
           (constr, (Value.Dataconstr { intrinsic; _ } as data_constr)) ->
        Seq.fold_left
          (fun (expected : (Constr.label, (dom, m) expected_branch) Abwd.t) (Pbij_between pbij) ->
            Bwd.Snoc
              (expected, (Constr.label_of_pbij constr pbij, Expected_branch (pbij, data_constr))))
          expected (all_pbij_between dim intrinsic))
      Bwd.Emp data_constrs in
  let user_branches, leftovers =
    Bwd.fold_left
      (fun ((userbrs, databrs) :
             (Constr.label, (dom, a, m) checkable_branch) Abwd.t
             * (Constr.label, (dom, m) expected_branch) Abwd.t)
           (label, Branch ({ value = xs; loc }, cube, body)) ->
        (* We check at the preprocessing stage that there are no duplicate constructors in the match.  A duplicate branch, or one for a constructor that the datatype doesn't have, is reported and ignored, so that the other branches can still be checked. *)
        if Abwd.mem label userbrs then (
          mortal ?loc (Duplicate_constructor_in_match label);
          (userbrs, databrs))
        else
          let databrs, databr = Abwd.extract label databrs in
          match databr with
          | None ->
              mortal ?loc (No_such_constructor_in_match (phead head, label));
              (userbrs, databrs)
          | Some (Expected_branch (pbij, Dataconstr { env; intrinsic; raising; ty; fntys = _ }))
            -> (
              match D.compare (cod_pbij pbij) intrinsic with
              | Neq -> fatal (Anomaly "dimension mismatch in merge_branches")
              | Eq -> (
                  (* The variables bound by the branch have the result dimension of the partial bijection. *)
                  let (Pbij (fins, _)) = pbij in
                  let s = cod_left_ins fins in
                  (* Check that the abstraction symbol matches the dimension of the discriminee.  A non-cube abstraction ↦ is allowed in a higher-dimensional match as long as none of the pattern variables it binds is a cube variable, i.e. all of them come with explicit boundaries.  If it is wrong, the branch can still be checked, since the variables it binds are determined by the constructor. *)
                  let xs =
                    match (cube, D.compare_zero s) with
                    | `Normal _, Pos _ when not (is_failed ty) ->
                        single_face_boundaries (pattern_faces s ty) xs
                    | _ -> xs in
                  (match (cube, D.compare_zero s) with
                  | `Normal loc, Pos _ ->
                      if not (Patternvars.all_boundary xs) then
                        mortal ?loc (Noncube_abstraction_in_higher_dimensional_match s)
                  | `Normal _, Zero -> ()
                  (* Cube abstractions ⤇ can be used with 0-dimensional discriminees if they're generated as part of a multiple/deep match clause that also includes some higher discriminess.  We check for errors in that when the outer match finishes. *)
                  | `Cube bs, Zero -> (
                      (* However, a branch for a higher constructor may bind only zero-dimensional variables even if the match is higher-dimensional. *)
                      match D.compare_zero dim with
                      | Zero -> ()
                      | Pos _ -> List.iter (fun b -> b.value := true) bs)
                  | `Cube bs, Pos _ -> List.iter (fun b -> b.value := true) bs);
                  (* We also check during preprocessing that the user has supplied the right number of pattern variable arguments to the constructor, which is the constructor's arity (the pi-depth of its stored function-type).  But if the constructor failed to typecheck, it has no known arity, and the branch will fail dependently when it is checked.  If the number is wrong, we report it and treat the branch like one for a constructor that failed, so that it fails dependently too. *)
                  let (Wrap arity) =
                    if is_failed ty then Fwn.Wrap (Patternvars.length xs) else pi_arity ty in
                  match Fwn.compare (Patternvars.length xs) arity with
                  | Neq ->
                      mortal ?loc
                        (Wrong_number_of_arguments_to_pattern
                           ( constr_of_label label,
                             Fwn.to_int (Patternvars.length xs) - Fwn.to_int arity ));
                      let br =
                        Checkable_branch
                          { xs; body = Some body; pbij; env; raising; ty = Term.Failed Kinetic }
                      in
                      (Snoc (userbrs, (label, br)), databrs)
                  | Eq ->
                      let br = Checkable_branch { xs; body = Some body; pbij; env; raising; ty } in
                      (Snoc (userbrs, (label, br)), databrs))))
      (Bwd.Emp, expected) user_branches in
  let omitted (Expected_branch (pbij, Value.Dataconstr { env; intrinsic; raising; ty; fntys = _ }))
      : (dom, a, m) checkable_branch =
    match D.compare (cod_pbij pbij) intrinsic with
    | Neq -> fatal (Anomaly "dimension mismatch in merge_branches")
    | Eq ->
        let (Wrap arity) = if is_failed ty then Fwn.Wrap Zero else pi_arity ty in
        let (Bplus plus_args) = Raw.Indexed.bplus arity in
        let xs = Patternvars.none plus_args in
        Checkable_branch { xs; body = None; pbij; env; raising; ty } in
  let unlabel (label, br) = (constr_of_label label, br) in
  if has_higher_constructors data_constrs then
    (* The type of a branch for a higher constructor depends on the values of the match on the constructors in its boundary, so we have to check the branches in the order that the constructors were declared, rather than the order that the user wrote them in. *)
    Bwd_extra.to_list_map
      (fun (label, exp) ->
        match Abwd.find_opt label user_branches with
        | Some br -> unlabel (label, br)
        | None -> unlabel (label, omitted exp))
      expected
  else
    (* If there are any constructors in the datatype left over that the user didn't supply branches for, we add them to the list at the end.  They will be tested for refutability. *)
    Bwd.prepend (Bwd.map unlabel user_branches)
      (Bwd_extra.to_list_map (fun (label, exp) -> unlabel (label, omitted exp)) leftovers)

(* When part of a higher comatch or match is checked in a degenerated context, the arguments of the constant or metavariable being defined must be raised to that context by readback and evaluation, and for that to make sense the head must become higher-dimensional also.  The latter happens at the bottom of the recursion on the spine, where the accumulated locks from any modal field projections put the contexts at the head's mode. *)
let rec degenerate_spine : type hm aa mode any a b r.
    (mode, a, b) Ctx.t ->
    (mode, r, b) env ->
    (hm, aa) potential_head ->
    (hm, mode, any, live, kinetic) apps ->
    (hm, aa) potential_head * (hm, mode, any, live, kinetic) apps =
 fun ctx degenv head apps ->
  let r = dim_env degenv in
  match apps with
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
      let head, newapps = degenerate_spine lctx ldegenv head apps in
      (head, Snoc (newapps, Field (newfilter, fldname, rn_k, newins)))
  | Snoc
      ( apps,
        Arg
          (type dom modality n m mz z)
          ((filter_nm, arg, appins) :
            (dom, modality, mode, n, m) Modality.filter_dim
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
          { map = (fun _ [ x ] -> [ readback_nf lctx x; readback_val lctx (Lazy.force x.ty) ]) }
          [ arg ] (Cons (Cons Nil)) in
      let ldegenv = lock_env degenv plus in
      (* Now we evaluate them in degenv to increase the dimension.  *)
      let sldegenv = act_env ldegenv (opt_op_of_opt_sface (Modality.sface_of_filter r filter_sr)) in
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
                               (sface_plus_sface (comp_sface fa (sface_of_tface fc)) sn kl fb)));
                    } in
                let ty = inst ty instargs in
                let newtm = { tm; ty = Lazy.from_val ty } in
                Hashtbl.add new_tm_tbl (SFace_of fab) newtm;
                newtm);
          }
          [ etms; etys ] in
      let head, newapps = degenerate_spine ctx degenv head apps in
      (head, Snoc (newapps, Arg (filter_sn_rm, newarg, newins)))
  | Snoc (_, Inst _) -> fatal (Anomaly "inst in eval-readback in degenerate_spine")

(* The output of checking a telescope includes an extended context. *)
type (_, _, _, _, _) checked_tel =
  | Checked_tel :
      ('mode, 'b, 'c, 'bc) Telescope.t * ('mode, 'ac, 'bc) Ctx.t
      -> ('mode, 'a, 'b, 'c, 'ac) checked_tel

(* The previous entry of a telescope being checked, for the following entries that share its type (see Raw.Same): its modality, its checked type in the context locked by that modality, and that type evaluated.  If it failed to typecheck, the checked type is Failed and the evaluated one is a failed type. *)
type (_, _) tel_prev =
  | Tel_prev :
      ('dom, 'modality, 'mode) Modality.t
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

(* The result of binding the variables of (part of) a tuple pattern in a let-binding (see synth_or_check_let): the context extended by those variables, and the checked version of the pattern. *)
type (_, _, _, _, _) bound_tuple =
  | Bound_tuple :
      ('mode, 'c, 'bc) Ctx.t * ('dom, 'modality, 'mode, 'b, 'bc) Term.tuple_pattern
      -> ('dom, 'modality, 'mode, 'c, 'b) bound_tuple

(* A field of a record type, as needed while binding a tuple pattern (see bind_let_pattern). *)
type 'e pattern_field = {
  entry : 'e;
  (* Whether the field is modally filtered away at the dimension of the bound term. *)
  filtered : [ `Filtered | `Present ];
  (* Whether the field is bound by a labeled component of the pattern. *)
  taken : [ `Taken | `Available ];
  (* Whether some earlier field of the record type is filtered away. *)
  filtered_before : bool;
}

type (_, _, _, _, _) bound_component =
  | Bound_component :
      ('mode, 'c, 'bc) Ctx.t * ('dom, 'modality, 'mode, 'b, 'bc) Term.let_pattern
      -> ('dom, 'modality, 'mode, 'c, 'b) bound_component

(* A field of a record type, as needed for a split (see prepare_split): its name, the adjunction of its modality (trivial for an ordinary field), and its type, which lives in the record's context locked by the right adjoint and extended by the self variable annotated by the left adjoint. *)
type (_, _, _) split_field =
  | Split_field : {
      fld : D.zero Field.t;
      adj : ('dom, 'f, 'g, 'gmode) Modalcell.adjunction;
      fld_plus_lock : ('ca, 'dom, 'g, 'gmode, 'cag) plus_lock;
      fldty : ('gmode, ('cag, ('f, 'n) dim_entry) snoc, kinetic) term;
    }
      -> ('dom, 'ca, 'n) split_field

(* The new variable for a field of a record type in a split, with the adjunction of its modality and its label. *)
type _ field_var =
  | Field_var :
      D.zero Field.t
      * ('dom, 'f, 'g, 'gmode) Modalcell.adjunction
      * string option
      * ('gmode, kinetic) value
      -> 'dom field_var

(* The context extended by new variables for the fields of a record type in a split (see ext_field_vars): the extended context, the new variables for the fields, and the SplitAnnotate/bcomp data relating the extended raw context to the body. *)
type (_, _, _, _) ext_field_vars =
  | Ext_field_vars : {
      ctx : ('mode, 'ac, 'em) Ctx.t;
      values : 'dom field_var list;
      annotate : ('mode, 'annotations, 'mode, 'mode, 'k, 'mode) SplitAnnotate.fwd_t;
      comp : ('mode, 'k, 'mode, 'e, unit, 'em) Tctx.bcomp;
    }
      -> ('mode, 'dom, 'ac, 'e) ext_field_vars

(* The data for a match against a tuple pattern (a "split"), computed from its discriminee and pattern (see prepare_split).  The discriminee is synthesized in the context locked by the window modality, and belongs to a record type evaluated at dimension m, of intrinsic dimension n (nonzero for a Gel-like record type).  Only the discriminee itself is split: its boundary, in all m+n directions, behaves like a parameter of the record type, so the new variables are ordinary (0-dimensional) variables whose types are instantiated at the projections of the boundary.  We store the discriminee and its boundary, the fields of the record type that exist at dimension m (a modal field whose left adjoint filters m disappears, as for a tuple, so it must be omitted from the pattern or given as a dot "."), and the type of the discriminee, which an explicit motive is a type family over; the pattern variables, the permutation of raw indices that makes them refer, in textual order, to the new variables bound in the order of the fields, and their names and the labels to display them with in the order of the fields; and the term of the discriminee as written by the user. *)
type (_, _, _, _) prepared_split =
  | Prepared_split : {
      window : ('dom, 'window, 'mode) Modality.t;
      plus_lock : ('b, 'mode, 'window, 'dom, 'bw) plus_lock;
      tm : ('dom, 'bw, kinetic) term;
      m : 'm D.t;
      mn : ('m, 'n, 'mn) D.plus;
      faces : ('mn, 'dom normal) CubeOf.t;
      env : ('dom, 'm, 'ca) env;
      sfields : ('dom, 'ca, 'n) split_field list;
      motive_dom : ('dom, 'bw, kinetic) term Lazy.t;
      xs : ('a, 'c, 'ac) Raw.Patternvars.t;
      perm : ('ac, 'ac) N.permute;
      field_names : string option list;
      field_labels : string option located list;
    }
      -> ('mode, 'a, 'ac, 'b) prepared_split

(* The m-dimensional tuple of the new variables for some fields, given in field order. *)
let field_tuple : type dom m. m D.t -> dom field_var list -> (dom, kinetic) value =
 fun m values ->
  let fields =
    Bwd_extra.of_list_map
      (fun (Field_var (fld, adj, lbl, v)) ->
        Value.StructfieldAbwd.Entry
          ( fld,
            Value.Structfield.Lower
              (adj, ready (Val v), if Option.is_some lbl then `Labeled else `Unlabeled) ))
      values in
  Value.Struct { fields; ins = ins_zero m; energy = Kinetic; eta = Eta }

(* The names of the (cube) variables in a list of pattern variables. *)
let rec patternvar_names : type a c ac. (a, c, ac) Raw.Patternvars.t -> string option list =
  function
  | [] -> []
  | Cube x :: xs -> x :: patternvar_names xs
  | Boundary _ :: _ -> fatal (Anomaly "boundary variable in tuple pattern")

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
        * ('mode, 'b, 'm) Term.branches Constr.Map.t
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
      | Error e -> modality_fatal "checking match" (e :> modality_error)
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

(* Whether a value, at the domain mode of the window modality of a match, is a free variable that the match can rebind, as an index or a boundary face of a discriminee: a free variable with no degeneracy, whose use is unkeyed, that isn't already in a table of the variables seen in the same match.  If so, we add it to the table and return its level; otherwise we return the reason it isn't.  Rebinding a variable rebinds what its *unkeyed* uses evaluate to, so a variable whose use is keyed cannot be rebound: the value we would bind is available only at the window's modality, not at the variable's own annotation.  Unkeyed means an identity 2-cell on the variable's own annotation, which here is the window. *)
let fresh_variable : type dom window mode.
    (dom, window, mode) Modality.t ->
    (level, unit) Hashtbl.t ->
    dom normal ->
    (level, string) Result.t =
 fun window seen x ->
  (* With glued evaluation, a value can be a glued neutral whose stored value unfolds to a free variable, e.g. a transport along a variable that has been refined to reflexivity.  Such a value can be rebound just as well as a bare variable, so we look through the unfolding. *)
  match view_term x.tm with
  | Neu { head = Live (Var { level; deg; key }); args = Emp; value; ty = _ } -> (
      match force_eval value with
      | Unrealized _ -> (
          if Option.is_none (is_id_deg deg) then Error "index variable has degeneracy"
          else
            match Modalcell.compare key (Modalcell.id window) with
            | Neq -> Error "index variable is keyed"
            | Eq ->
                if Hashtbl.mem seen level then Error "duplicate variable in indices"
                else (
                  Hashtbl.add seen level ();
                  Ok level))
      | _ -> fatal (Anomaly "local variable bound to a potential term"))
  | _ -> Error "index is not a free variable"

(* If a value is a free variable of a context, with no degeneracy and whose use is unkeyed, look it up there.  A match or split whose discriminee is a variable let-bound to such a value, such as a face of a cube variable that an earlier split has rebound to a face of a new cube (see split_boundary_ctx), refines that variable instead, just as it would if the let-bound variable were the free one.  Since values are evaluated, this looks through any chain of let-bindings; and as for fresh_variable, it looks through the unfolding of a glued neutral. *)
let free_variable_lookup : type mode a b dom field.
    (mode, a, b) Ctx.t -> dom normal -> (mode, b, field) Ctx.Ordered.lookup option =
 fun ctx x ->
  match view_term x.tm with
  | Neu { head = Live (Var { level; deg; key }); args = Emp; value; ty = _ } -> (
      match (force_eval value, is_id_deg deg) with
      | Unrealized _, Some _ -> (
          match Ctx.find_level ctx level with
          | Some (Lookup { result; value; dirt; insert; modality; plus }) -> (
              match (Modalcell.compare key (Modalcell.id modality), result) with
              | Eq, `Var v -> Some (Lookup { result = `Var v; value; dirt; insert; modality; plus })
              | Eq, `Field _ -> .
              | Neq, _ -> None)
          | None -> None)
      | _ -> None)
  | _ -> None

(* The context in which to bind the new variables of a split, extended by a cube of new variables for the boundary of its discriminee if necessary (see Term.split_boundary), and the faces of the discriminee and its boundary with those variables substituted.  The faces of the boundary aren't split, since they behave like parameters.  So when they are separate variables, they stay where they are in the context, and the new variables for the fields, whose types mention them, can be inserted after them.  But a cube of variables is a single context entry, so when the discriminee is a face of a cube variable that isn't a vertex, the new variables for the fields can't be inserted between the discriminee and the faces of its boundary in that cube, and rebinding would fail.  So we rebind the free faces of that cube that lie strictly below the discriminee to the corresponding faces of a new cube of variables, of the same dimension, which comes before the new variables for the fields; its other faces, including its top face, are missing.  (It is an invariant of cube variables that the type of each face depends only on the faces below it in the cube, even through let-bindings of those faces, so no other face of the cube can appear in the type of the discriminee.)  Since the cube being split then moves after the new variables, the types of all the new variables, and the faces of the boundary that the types of the fields mention, must not mention its faces, so we substitute the new variables for them by readback and evaluation.  The new cube is invisible, being bound by nothing that the user wrote, but it is named after the cube it replaces faces of, for display; when the faces it replaces are let-bound to its free faces, it is displayed under their names instead (see Unparse.find_links). *)
type (_, _, _, _, _, _, _) split_boundary_ctx =
  | Split_boundary_ctx : {
      ctx : ('mode, 'a, 'b2) Ctx.t;
      boundary : ('dom, 'window, 'bw, 'b, 'b2) Term.split_boundary;
      faces : ('mn, 'dom normal) CubeOf.t;
    }
      -> ('mode, 'dom, 'window, 'bw, 'a, 'b, 'mn) split_boundary_ctx

let split_boundary_ctx : type mode dom window a b bw mn.
    (mode, a, b) Ctx.t ->
    (dom, window, mode) Modality.t ->
    (b, mode, window, dom, bw) plus_lock ->
    level ->
    (mn, dom normal) CubeOf.t ->
    (level, dom normal) Hashtbl.t ->
    (mode, dom, window, bw, a, b, mn) split_boundary_ctx =
 fun ctx window plus_lock level faces new_vals ->
  let (Cube_of_level (cube, fa)) =
    match Ctx.cube_of_level ctx (Modality.src window) level with
    | Some c -> c
    | None -> fatal (Anomaly "split discriminee not found in context") in
  (* The levels of the free faces of the cube strictly below the discriminee, with the bindings to replace them by when substituting. *)
  let tbl = Hashtbl.create 10 in
  CubeOf.miter
    {
      it =
        (fun fb [ b ] ->
          match (is_id_sface fb, Binding.level b) with
          | None, Some l -> Hashtbl.add tbl l (Binding.unknown ())
          | _ -> ());
    }
    [ CubeOf.subcube fa cube ];
  if Hashtbl.length tbl = 0 then Split_boundary_ctx { ctx; boundary = No_boundary; faces }
  else
    (* We substitute by evaluating in a copy of the context in which the variables being rebound are let-bound to the new ones, which we specify as we create them, lower faces first. *)
    let lctx = Ctx.lock_to ctx window plus_lock in
    let slctx = Ctx.lock_to (Ctx.replace_bindings ctx (Modality.src window) tbl) window plus_lock in
    let subst_val v = eval_term (Ctx.env slctx) (readback_val lctx v) in
    let ylevel = Ctx.level ctx in
    let j = ref 0 in
    let [ bindings; tms ] =
      CubeOf.pmap
        {
          map =
            (fun _ [ b ] ->
              match Binding.level b with
              | Some l when Hashtbl.mem tbl l ->
                  let nf = Binding.value b in
                  let ty = subst_val (Lazy.force nf.ty) in
                  let lvl = (ylevel, !j) in
                  j := !j + 1;
                  let v = { tm = var window lvl ty; ty = Lazy.from_val ty } in
                  Binding.specify (Hashtbl.find tbl l) None v;
                  Hashtbl.add new_vals l v;
                  [ Binding.make (Some lvl) v; Some (readback_nf lctx nf) ]
              | _ -> [ Binding.missing (Code.Anomaly "missing face of split boundary"); None ]);
        }
        [ cube ] (Cons (Cons Nil)) in
    (* The discriminee itself is left alone; its boundary is substituted. *)
    let faces =
      CubeOf.mmap
        {
          map =
            (fun fb [ nf ] ->
              match is_id_sface fb with
              | Some _ -> nf
              (* A face of the boundary needn't be neutral, e.g. if an earlier split rebound it to a tuple, so we read it back at its type. *)
              | None ->
                  {
                    tm = eval_term (Ctx.env slctx) (readback_nf lctx nf);
                    ty = Lazy.from_val (subst_val (Lazy.force nf.ty));
                  });
        }
        [ faces ] in
    let name = Ctx.name_of_level ctx level in
    Split_boundary_ctx
      { ctx = Ctx.invis ?name ctx window bindings; boundary = Boundary { name; tms }; faces }

(* Whether the window modality of a match against a variable, if given, is the variable's modal annotation, as it must be for the match to refine.  If not, the match falls back to a non-refining one, whose discriminee is synthesized in the context locked by the window, which succeeds if there is a unique key relating the annotation to the window. *)
let window_is_annotation : type mode a b dom modality.
    (mode, a, b) Ctx.t ->
    string located list located option ->
    (dom, modality, mode) Modality.t ->
    bool =
 fun ctx window_name modality ->
  match window_name with
  | None -> true
  | Some w -> (
      match Modality.of_name_tgt (Ctx.mode ctx) w.value with
      | Error e -> modality_fatal "checking match" (e :> modality_error)
      | Ok (Wrap window) -> (
          match Modality.compare window modality with
          | Eq -> true
          | Neq -> false))

(* Refuting a discriminee is matching against it with no branches, so the window it is refuted under must be one that a match against an empty datatype could use.  The datatype, being empty, is nonrecursive and not single-constructor, so check_window_transparency's condition comes down to this. *)
let refuting_window : type dom window mode. (dom, window, mode) Modality.t -> bool =
 fun mu ->
  match Modality.compare_id mu with
  | Eq -> true
  | Neq -> (
      match Modality.transparency mu with
      | `Any | `Finitary | `Nonrecursive -> true
      | `Singleton | `None -> false)

(* Resolve the recursion verdict of a datatype by chasing the recorded verdicts of any blocking metavariables through Global, just as evaluation of a term containing metavariables consults their definitions.  A hole that has been solved has the verdict of its solution recorded; a still-unsolved hole remains unknown (and is treated conservatively as recursive by the window check, but nothing is cached, so a later check after solving it can succeed). *)
let rec chase_recursion : Positivity.recursion -> [ `Nonrecursive | `Direct | `Recursive | `Unknown ]
    = function
  | `Nonrecursive -> `Nonrecursive
  | `Direct -> `Direct
  | `Recursive -> `Recursive
  | `Unknown ms ->
      Meta.WrapSet.fold
        (fun (Meta.Wrap m) acc ->
          match acc with
          | `Recursive -> `Recursive
          | `Nonrecursive | `Direct | `Unknown -> (
              let (df : _ Metadef.t) = Global.find_meta m in
              match df.tm with
              | `Defined _ -> (
                  match (chase_recursion df.recursion, acc) with
                  | `Recursive, _ | _, `Recursive -> `Recursive
                  (* As in Positivity.merge, a direct occurrence together with something still unknown has to be rounded up rather than left unknown. *)
                  | `Direct, `Unknown | `Unknown, `Direct -> `Recursive
                  | `Direct, (`Direct | `Nonrecursive) | `Nonrecursive, `Direct -> `Direct
                  | `Unknown, (`Unknown | `Nonrecursive) | `Nonrecursive, `Unknown -> `Unknown
                  | `Nonrecursive, `Nonrecursive -> `Nonrecursive)
              | `Axiom | `Undefined -> (
                  match acc with
                  | `Direct -> `Recursive
                  | _ -> `Unknown)))
        ms `Nonrecursive

(* What can be matched against inside a window depends on the transparency of its modality: [`Any] allows any datatype, [`Finitary] one whose recursive occurrences are all direct, [`Nonrecursive] only one with no recursive constructors at all, [`Singleton] only one that in addition has a single constructor, and [`None] nothing at all.  The identity window modality is always allowed; as the empty composite its transparency is [`Any] anyway, but we special-case it so that mode theories don't have to worry about it. *)
let check_window_transparency : type dom window mode k a.
    (dom, window, mode) Modality.t -> (k, a) Abwd.t -> Positivity.recursion -> unit =
 fun window constrs recursive ->
  match Modality.compare_id window with
  | Eq -> ()
  | Neq -> (
      let single =
        match Abwd.bindings constrs with
        | [ _ ] -> true
        | _ -> false in
      match (Modality.transparency window, chase_recursion recursive) with
      | `Any, _ -> ()
      | `Finitary, (`Nonrecursive | `Direct) -> ()
      | `Nonrecursive, `Nonrecursive -> ()
      | `Singleton, `Nonrecursive when single -> ()
      | t, r -> fatal (Nontransparent_window_modality (window, t, single, r)))

(* Report every constructor of a datatype as missing from an empty match that failed to refute anything, as a non-empty match would report each constructor it lacks. *)
let constructor_labels : type mode m.
    m D.t -> (Constr.t, (mode, m) Value.dataconstr) Abwd.t -> Constr.label Bwd.t =
 fun dim constrs ->
  Bwd.fold_left
    (fun labels (c, Value.Dataconstr { intrinsic; _ }) ->
      Seq.fold_left
        (fun labels (Pbij_between pbij) -> Bwd.Snoc (labels, Constr.label_of_pbij c pbij))
        labels (all_pbij_between dim intrinsic))
    Bwd.Emp constrs

let missing_constructors : type b. Constr.label Bwd.t -> b =
 fun constrs ->
  match constrs with
  | Emp -> fatal (Anomaly "no constructors to report missing")
  | Snoc _ ->
      Mbwd.miter (fun [ c ] -> mortal (Missing_constructor_in_match c)) [ constrs ];
      fatal (Fatalize "missing_constructors")

(* A component of a tuple or comatch supplied by the user, while checking it: either given, as a term or a dot ".", and not yet assigned to a field, or already taken by a field.  In the former case we also have the list of any later components with the same label, which are erroneous, but which we check too so as to report any errors in them. *)
type 'a struct_component = [ `Given of 'a check option * 'a check option located Bwd.t | `Taken ]

(* Check the duplicates of a component, reporting any errors in them.  A dot has nothing to check. *)
let check_duplicates (dups : 'a check option located Bwd.t) (check : 'a check located -> unit) =
  Bwd.iter
    (fun ({ value; loc } : _ located) ->
      match value with
      | None -> ()
      | Some value -> Reporter.mortalize ~fallback:(fun () -> ()) @@ fun () -> check { value; loc })
    dups

(* Whether a let-bound value contains a case tree construct, so that it must be bound to a metavariable (see synth_or_check_let).  This is decided syntactically by following exactly the subterms to which checking passes on the status of the term being checked: those of constructs that can be either case trees or ordinary terms, such as the bodies of abstractions, the components of tuples, ascribed terms, and the bodies of let-bindings.  A construct that can only be a case tree, such as a match or comatch, means yes; a construct that checks its subterms as ordinary terms, such as an application or a constructor, means no for that subterm.  It should agree with the checker: if it says no, then checking the value as a kinetic term never encounters a case tree construct.  (If it did, the construct would be treated like any other case tree construct in a kinetic term, i.e. bound to a metavariable of its own with a hint (see kinetic_of_potential), which is correct but not what the user would expect for a let-bound value.) *)
let rec check_has_case_tree : type a. a check -> bool = function
  | Synth stm -> synth_has_case_tree stm
  | Lam { body; _ } -> check_has_case_tree body.value
  | Struct (Eta, fields) ->
      Bwd.exists
        (fun (_, _, (tm : _ located)) -> Option.fold ~none:false ~some:check_has_case_tree tm.value)
        fields
  | Struct (Noeta, _) | Empty_co_match | Refute _ | Data _ | Codata _ | Record _ | SelfRecord _ ->
      true
  | Realize tm -> check_has_case_tree tm
  | Weaken (tm, _) -> check_has_case_tree tm
  | First alts -> List.exists (fun (_, tm, _) -> check_has_case_tree tm) alts
  | Constr _ | Numeral _ | Hole _ | ImplicitApp _ | Oracle _ -> false
  | Embed _ -> .

and synth_has_case_tree : type a. a synth -> bool = function
  | Match _ | Split _ -> true
  (* The bound values of nested lets are checked separately, as their own let-bindings; only their bodies inherit the status. *)
  | Let { body; _ } -> check_has_case_tree body.value
  | Letrec (_, _, body) -> check_has_case_tree body.value
  | Asc (tm, _) -> check_has_case_tree tm.value
  | AscLam (_, _, _, body) -> synth_has_case_tree body.value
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
  | ImplicitSApp _
  | Calc _ -> false

(* The locking modality of a field projection without a locking annotation, if its head is a variable or a constant (possibly with a key).  In general we can't know the adjunction of the field until the head synthesizes, and we can't synthesize the head until we know the modality to lock its context by.  But the type of a variable is stored in the context whatever locks lie to its right (they only determine whether, and with what key, it can be used there), and the type of a constant is closed, so we can look up the field in that type without synthesizing anything, and use the left adjoint of its adjunction as if the user had written it.  This is only a guess: synthesizing the head behind that lock, and projecting the field, check everything as usual (a key can change the parameters of the type, but not which record type it is).  So whenever anything goes wrong we return None, and the identity modality is used, which produces the same errors as without this inference. *)
let rec infer_field_lock : type mode a b.
    (mode, a, b) Ctx.t ->
    a synth ->
    [ `Name of string * int list | `Int of int ] ->
    mode Modality.src_wrapped option =
 fun ctx tm fld ->
  let rec of_ty : type dom. (dom, kinetic) value -> mode Modality.src_wrapped option =
   fun ty ->
    match view_term ty with
    | Neu { head = Failed _; _ } -> None
    | Neu { value; _ } -> (
        match force_eval value with
        | Val (Canonical { canonical = Codata { fields; _ }; _ }) -> (
            let entry =
              match fld with
              | `Name (name, _) -> CodatafieldAbwd.find_string_opt fields name
              | `Int k -> List.nth_opt (Bwd.to_list fields) k in
            match entry with
            | Some (Entry (_, Codatafield (_, adj, _, _))) -> (
                let left = Modalcell.adj_left adj in
                match Modal.Mode.compare (Modality.tgt left) (Ctx.mode ctx) with
                | Eq -> Some (Wrap left)
                | Neq -> None)
            | None -> None)
        | Realize ty -> of_ty ty
        | _ -> None)
    | _ -> None in
  Reporter.discard_errors ~fallback:(fun () -> None) @@ fun () ->
  match tm with
  | Var i -> (
      match Ctx.lookup ctx i with
      | Found (Lookup { result = `Var _; value; _ }) -> of_ty (Lazy.force value.ty)
      | Found (Lookup { result = `Field (_, field); value; modality; _ }) ->
          (* An illusory field-access variable has the type of a (nonmodal) field of its self variable, as in synth. *)
          of_ty
            (tyof_field
               (Modality.id (Modality.src modality))
               value.tm (Lazy.force value.ty) field (ins_zero D.zero))
      | Aliased { value; _ } -> of_ty (Lazy.force value.ty))
  | Const name ->
      let (Definition { mode; ty; _ }) = Global.find_const name in
      of_ty (eval_term (Emp (mode, D.zero)) ty)
  | Key (tm, _) -> infer_field_lock ctx tm.value fld
  | _ -> None

(* The meaning of a key in a context, together with the locks at the end of the context that its vertical target matches. *)
type (_, _) key_in_ctx =
  | Key_in_ctx :
      ('mode, 'm, 'n, 'b) Modalcell.t * ('ac, 'b, 'n, 'mode) found_plus_with_locks
      -> ('mode, 'ac) key_in_ctx

let key_in_ctx : type mode a b.
    string -> (mode, a, b) Ctx.t -> string list located -> (mode, b) key_in_ctx =
 fun op ctx keyname ->
  let matches (Wrap cell : mode Modalcell.cod2_wrapped) =
    Option.map
      (fun found -> Key_in_ctx (cell, found))
      (find_plus_with_locks (Ctx.tctx ctx) (Modalcell.vtgt cell)) in
  match Modalcell.of_name (Ctx.mode ctx) matches keyname with
  | Ok key -> key
  | Error (`Key_mismatch (name, cells)) ->
      let (Wrap ctx_lock) = Ctx.total_locks ctx in
      fatal ?loc:name.loc (Key_mismatch (name.value, cells, ctx_lock))
  | Error ((`Not_found _ | `Wrong_src _) as e) -> modalcell_fatal op e

(* Whether a term that is syntactically synthesizing has all the synthesizing subterms that it needs in order to actually synthesize.  This is used to decide up front, without backtracking, whether to synthesize a term or check it.  It's only syntactic, so a term may of course still fail to synthesize for other reasons, such as a failure in typechecking one of its subterms. *)
let rec synth_has_synth : type a. a synth -> bool = function
  | Var _ | Const _ | UU _ | Pi _ | InstHigherPi _ | Asc _ | Fail _ -> true
  | Field (tm, _, _) | Key (tm, _) -> synth_has_synth tm.value
  | HigherPi (_, _, dom, cod) -> synth_has_synth dom.value && synth_has_synth cod.value
  | AscLam (_, _, _, body) -> synth_has_synth body.value
  | App (fn, _, _) -> head_has_synth fn.value
  | Let { tm = v; body; _ } -> synth_has_synth v.value && check_has_synth body.value
  | Split { sort = `Explicit _; _ } -> true
  | Split { tm; body; _ } -> synth_has_synth tm.value && check_has_synth body.value
  | Letrec (_, _, body) -> check_has_synth body.value
  | Letonly (_, _, body) -> synth_has_synth body.value
  | Act (_, _, Some x) -> check_has_synth x.value
  | Act (_, _, None) -> false
  | Match { tm; sort = `Explicit _; _ } -> synth_has_synth tm.value
  | Match { tm; branches; _ } ->
      synth_has_synth tm.value
      && Bwd.exists (fun (_, Branch (_, _, body)) -> check_has_synth body.value) branches
  | ImplicitSApp (fn, _, arg) -> synth_has_synth fn.value && synth_has_synth arg.value
  | SFirst (alts, _) -> List.exists (fun (_, tm, _) -> synth_has_synth tm) alts
  | Calc (x, _) -> synth_has_synth x.value

and check_has_synth : type a. a check -> bool = function
  | Synth tm -> synth_has_synth tm
  | _ -> false

(* The head of an application can also be a degeneracy of a placeholder, if it is one for types (see synth_or_check_apps). *)
and head_has_synth : type a. a check -> bool = function
  | Synth (Act (_, _, Some x)) -> head_has_synth x.value
  | tm -> check_has_synth tm

(* Check a term or case tree (depending on the energy: terms are kinetic, case trees are potential). *)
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
    (* A Let is a "synthesizing" term so that it *can* synthesize, but in checking position it checks instead. *)
    | Synth (Let { modality; tm = v; pattern = pat; body }), _ ->
        let clet, Not_some = synth_or_check_let status ctx pat modality v body (Some ty) in
        clet
    | Synth (Letrec (vtys, vs, body)), _ ->
        let clet, Not_some = synth_or_check_letrec status ctx vtys vs body (Some ty) in
        clet
    | Synth (Act (str, spec, x) as stm), _ -> (
        (* An action can always synthesize, but can usually also check.  To check, we interpret its degeneracy on the dimension of the type, which must be (a prefix of) its domain. *)
        let (Full_tube tyargs) = get_tyargs ty "type of checking degeneracy" in
        match (deg_of_spec_dom spec (TubeOf.inst tyargs), x) with
        (* The argument of a pure symmetry doesn't appear in the boundary of its type, so it can't be a placeholder. *)
        | _, None when spec_is_perm spec ->
            fatal (Missing_argument_of_degeneracy (`Placeholder, str.value))
        | Unsatisfied needed, _ ->
            (* If the user has given a degenerated term that synthesizes but doesn't match the checking type, we want the error reported to be Unequal_synthesized_type.  So we fall back to synthesizing, reporting the low-dimensional error in case of a failure to synthesize. *)
            let got = TubeOf.inst tyargs in
            let nosynth =
              diagnostic
                (if spec_is_perm spec then
                   Low_dimensional_argument_of_degeneracy { name = str.value; needed; got }
                 else Low_dimensional_type_of_degeneracy { name = str.value; needed; got }) in
            check_of_synth ~nosynth status ctx stm tm.loc ty
        | Resolved (Any_deg fa), _ -> (
            match (perm_of_deg fa, x) with
            | Some pfa, Some x -> (
                (* It can check if its degeneracy is a pure permutation, since then the type of the argument can be inferred by applying the inverse permutation to the ambient type. *)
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
            | Some _, None -> fatal (Anomaly "pure symmetry of placeholder not caught earlier")
            | None, _ -> (
                (* It can also check if it is *not* a permutation and the arity is positive, since then we can extract the needed type of its argument from the boundary of the type it is checking against. *)
                match D.factor (TubeOf.inst tyargs) (dom_deg fa) with
                | None ->
                    (* Again, in this case, if the term synthesizes, we want the error reported to be Unequal_synthesized_type.  So we fall back to synthesizing if the checking type doesn't symmetrize, reporting the low-dimensional error in case of a failure to synthesize. *)
                    let nosynth =
                      diagnostic
                        ((low_dim_ty_err str.value).make ~got:(TubeOf.inst tyargs)
                           ~needed:(dom_deg fa)) in
                    check_of_synth ~nosynth status ctx stm tm.loc ty
                | Some (Factor nk) -> (
                    let (Plus mk) = D.plus (D.plus_right nk) in
                    let fa = deg_plus fa mk nk in
                    (* If the arity of a degenerated direction is zero, or if one of them is external (since then we'd have to un-key the boundary somehow to get the term to degenerate), we just give up and try to synthesize. *)
                    match (section_of_deg fa, locking fa) with
                    | None, _ | Some _, true -> (
                        match x with
                        | Some _ -> check_of_synth status ctx stm tm.loc ty
                        | None -> fatal (Missing_argument_of_degeneracy (`Placeholder, str.value)))
                    | Some (Face (fs, fp)), false -> (
                        match pface_of_sface fs with
                        | `Id _ ->
                            fatal
                              (Anomaly "non-permutation degeneracy doesn't have a proper section")
                        | `Proper fs -> (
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
                            match subtype_of ctx sty ty with
                            | Ok () ->
                                realize status
                                  (Term.Act
                                     ( Kinetic,
                                       cx,
                                       fa,
                                       ( sort_of_ty ctx (view_type ty "checking act"),
                                         canonical_head cx ) ))
                            | Error why ->
                                fatal
                                  (Unequal_synthesized_type
                                     {
                                       got = PVal (ctx, sty);
                                       expected = PVal (ctx, ty);
                                       which = None;
                                       why;
                                     })))))))
    (* Similarly, an application can always synthesize, but can also check, as a non-dependent application, if enough domains are ascribed or arguments are synthesizing. *)
    | Synth (App _), _ -> (
        let fn, args = spine tm in
        let ctm, sty = synth_or_check_apps ctx fn args (Some ty) in
        (* We still have to check that the synthesized type is correct, as in check_of_synth. *)
        match subtype_of ctx sty ty with
        | Ok () -> realize status ctm
        | Error why ->
            fatal
              (Unequal_synthesized_type
                 { got = PVal (ctx, sty); expected = PVal (ctx, ty); which = None; why }))
    | Lam { name = { value = x; loc = xloc }; cube; implicit; dom; body }, _ -> (
        match view_type ~severity ty "typechecking lambda" with
        | Canonical
            ( _,
              Pi
                (type dom modality n)
                ({ x = _; filter; doms; cods } : (dom, modality, mode, n, _) pi_args),
              ins,
              tyargs ) -> (
            let modality = Modality.filter_modality filter in
            let Eq = eq_of_ins_zero ins in
            (* TODO: Move this into a helper function, it's too long to go in here. *)
            (* m is the outer (unfiltered) dimension of the pi-type; k is the filtered dimension at which the bound variables live. *)
            let m = BindCube.dim cods in
            let k = CubeOf.dim doms in
            (* If the domain was supplied, the lambda must be zero-dimensional, and the supplied domain must match the checking domain, including its modality, or at least contain it as a subtype (contravariance!).  If only a modality was supplied, we just check that.  Since the variable is bound at the checking domain anyway, if the supplied one is wrong we can go on to check the body. *)
            let check_dmod (dmod : string located list located) =
              match Modality.compare_name dmod.value modality with
              | Ok () -> ()
              | Error (`Unequal (Wrap m)) ->
                  fatal ?loc:dmod.loc ~severity:Asai.Diagnostic.Error
                    (Modality_mismatch (`User, "checking ascribed lambda", m, modality))
              | Error ((`Not_found _ | `Wrong_tgt _) as e) ->
                  modality_fatal "checking ascribed lambda" (e :> modality_error) in
            (match (dom, D.compare_zero m) with
            | None, _ -> ()
            | Some (dmod, None), _ ->
                Reporter.mortalize ~fallback:(fun () -> ()) @@ fun () -> check_dmod dmod
            | Some (_, Some _), Pos _ -> fatal (Unimplemented "domain-ascribed higher abstractions")
            | Some (dmod, Some dom), Zero -> (
                Reporter.mortalize ~fallback:(fun () -> ()) @@ fun () ->
                check_dmod dmod;
                let (Locked (_, lctx)) = Ctx.lock ctx modality in
                let cdom = check Kinetic lctx dom (universe (Modality.src modality) D.zero) in
                let edom = eval_term (Ctx.env lctx) cdom in
                match subtype_of lctx (CubeOf.find_top doms) edom with
                | Ok () -> ()
                | Error why ->
                    fatal ?loc:dom.loc
                      (Unequal_synthesized_type
                         {
                           got = PVal (lctx, edom);
                           expected = PVal (lctx, CubeOf.find_top doms);
                           which = None;
                           why;
                         })));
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
                      Snoc (args, Arg (filter, arg, ins_zero m)),
                      fun tm -> hyp (Lam (xs, m, filter, tm)) ) in
            (* Apply and instantiate the codomain to those arguments to get a type to check the body at. *)
            let output = tyof_app cods tyargs filter newargs in
            match cube.value with
            (* If the abstraction is not a cube, we slurp up the right number of lambdas for the dimension of the pi-type, requiring all but the top variable to be {implicit}, and pick up the body inside them.  We do this by building a cube of variables of the right dimension while maintaining the current term as an indexed state.  We also build a sum of raw lengths, since we need that to extend the context.  Note that we never need to manually "count" how many faces there are in a cube of any dimension, or discuss how to put them in order: the counting and ordering is handled automatically by iterating through a cube. *)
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
                                        cube = { value = `Normal; _ };
                                        implicit;
                                        dom = _;
                                        body;
                                      };
                                  _;
                                } ) -> (
                              match (is_id_sface fa, implicit) with
                              | Some _, `Implicit ->
                                  fatal ?loc:name.loc
                                    (Unexpected_implicitness
                                       (`Implicit, "abstraction", "expecting explicit variable"))
                              | None, `Explicit ->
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
                    let ctx = Ctx.vis ctx modality D.zero (D.zero_plus k) names newnfs af in
                    Lam (xs, m, filter, check (mkstatus xs status) ctx body output)
                | Wrap (_, Missing j) -> fatal ?loc:cube.loc (Not_enough_lambdas j))
            | `Cube absdim -> (
                (match D.compare_zero m with
                | Zero -> mortal ?loc:cube.loc (Zero_dimensional_cube_abstraction "function")
                | Pos _ -> ());
                match implicit with
                | `Implicit -> fatal (Unimplemented "general implicit functions")
                | `Explicit ->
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
                    let ctx = Ctx.cube_vis ctx modality x newnfs in
                    Lam (xs, m, filter, check (mkstatus xs status) ctx body output)))
        | _ -> fatal (Checking_lambda_at_nonfunction (PVal (ctx, ty))))
    | Struct (Noeta, tms), Potential _ -> (
        match view_type ~severity ty "typechecking comatch" with
        | Canonical (name, Codata ({ eta = Noeta; _ } as codata_args), ins, tyargs) ->
            let mn = is_id_ins ins <|> Comatching_at_degenerated_codata (phead name) in
            check_struct status Noeta ctx ty (cod_left_ins ins) mn codata_args tyargs tms
        | _ -> fatal (Comatching_at_noncodata (PVal (ctx, ty))))
    | Struct (Eta, tms), _ -> (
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
        let zero = { value = (Constr.intern "zero", []); loc = tm.loc } in
        let one = { value = (Constr.intern "one", []); loc = tm.loc } in
        let suc = { value = (Constr.intern "suc", []); loc = tm.loc } in
        let quot = { value = (Constr.intern "quot", []); loc = tm.loc } in
        let expl tm : _ * [ `Implicit | `Explicit ] located = (tm, locate_opt tm.loc `Explicit) in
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
    | Synth (Split { tm; window; labels; xs; body; sort = `Implicit; highers }), Potential _ ->
        check_split status ctx tm window labels xs body `Implicit highers ty
    | Synth (Split { tm; window; labels; xs; body; sort = `Nondep; highers }), Potential _ ->
        check_split status ctx tm window labels xs body `Nondep highers ty
    (* A match against a tuple pattern with an explicit motive synthesizes, so it is caught by the catch-all for checking synthesizing terms, below. *)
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
        | _, _ -> check status ctx { value = Struct (Noeta, Emp); loc = tm.loc } ty)
    | Refute (tms, i), Potential _ -> check_refute ctx tms i
    (* Now we go through the canonical types. *)
    | Codata (fields, hints), Potential (head, apps, _) -> (
        match view_type ~severity ty "typechecking codata" with
        | Canonical (_, UU (_mode, dim), ins, tyargs) -> (
            (* Higher-dimensional types in the direction of higher observational type theory must be defined with glue, since they must be fibrant.  In other directions they can be defined directly. *)
            match (Hott.occurs dim, Endpoints.hott (), !gel_ok) with
            | true, Some _, false ->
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
            (* Higher-dimensional types in the direction of higher observational type theory must be defined with glue, since they must be fibrant.  In other directions they can be defined directly. *)
            match (Hott.occurs dim, Endpoints.hott (), !gel_ok) with
            | true, Some _, false ->
                fatal (Unimplemented "general higher-dimensional types in HOTT: use glue")
            | _ -> (
                let Eq = eq_of_ins_zero ins in
                let has_higher_fields =
                  Bwd.fold_left
                    (fun acc (({ value = Field.Wrap fld; _ } : _ located), _) ->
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
            (* Higher-dimensional types in the direction of higher observational type theory must be defined with glue, since they must be fibrant.  In other directions they can be defined directly. *)
            match (Hott.occurs dim, Endpoints.hott (), !gel_ok) with
            | true, Some _, false ->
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
    | Synth (Split _), Kinetic -> kinetic_of_potential ctx tm ty "match"
    | Refute _, Kinetic -> kinetic_of_potential ctx tm ty "match"
    | Codata _, Kinetic -> kinetic_of_potential ctx tm ty "codata"
    | SelfRecord _, Kinetic -> kinetic_of_potential ctx tm ty "sig"
    | Record _, Kinetic -> kinetic_of_potential ctx tm ty "sig"
    | Data _, Kinetic -> kinetic_of_potential ctx tm ty "data"
    (* If the user left a hole, we create an eternal metavariable. *)
    | Hole { scope = vars; loc = pos; li; ri; stops; num }, _ ->
        (* Holes aren't numbered by the file they appear in. *)
        let meta =
          Meta.make_hole (Ctx.mode ctx) (Ctx.raw_length ctx) (Ctx.tctx ctx) (energy status) in
        num := Meta.hole_number meta;
        (* Like the context of any metavariable, a hole's context and type are read back for internal use rather than display, since they are also used to check its eventual solution.  The printer for holes re-evaluates them and reads them back again for display. *)
        let ty = readback_val ctx ty in
        let termctx = readback_ctx ctx in
        Global.add_hole meta pos ~vars ~termctx ~ty ~status ~li ~ri ~stops;
        (* The hole might be solved later with a term containing occurrences of currently-being-defined constants, so we record it as blocking any enclosing occurrence-analysis scope. *)
        Positivity.record_hole meta;
        Meta (meta, energy status)
    (* If we have a synthesizing term, we synthesize it. *)
    | Synth stm, _ -> check_of_synth status ctx stm tm.loc ty
    (* We pass through case tree leaf markers *)
    | Realize ktm, Potential _ -> Realize (check Kinetic ctx (locate_opt tm.loc ktm) ty)
    | Realize ktm, Kinetic -> check Kinetic ctx (locate_opt tm.loc ktm) ty
    (* Nothing is embedded *)
    | Embed _, _ -> .
    (* If we're using the checking type, or an argument of it, as an implicit first argument: *)
    | ImplicitApp (fn, src, args), _ -> (
        (* Now we act like synth on an application. *)
        let sfn, sty = synth Kinetic ctx fn in
        match view_type sty "ImplicitApp" with
        | Canonical (_, Pi { x = _; filter; doms; cods }, ins, tyargs) -> (
            let Eq = eq_of_ins_zero ins in
            let modality = Modality.filter_modality filter in
            (* Only 0-dimensional and non-modal applications are allowed. *)
            match (D.compare (CubeOf.dim doms) D.zero, Modality.compare_id modality) with
            | Eq, Eq -> (
                let dom = CubeOf.find_top doms in
                (* The implicit argument, as a value, and read back so we can put it as the first argument in the generated term. *)
                let arg, carg =
                  match src with
                  | `Goal -> (
                      (* The first argument must be a type. *)
                      match view_type dom "ImplicitApp argument" with
                      | Canonical (_, UU _, _, _) -> (ty, readback_val ctx ty)
                      | _ ->
                          fatal ?loc:fn.loc
                            (Anomaly "first argument of an ImplicitApp is not of type Type"))
                  | `Goal_arg i -> (
                      (* The argument we find must also have the type of the function's first argument; if it doesn't, the goal isn't of the shape this function proves, which is the same mistake as its not having such an argument at all, so we report it the same way. *)
                      match implicit_goal_arg ctx ty i with
                      | Some nf when Result.is_ok (equal_val ctx (Lazy.force nf.ty) dom) ->
                          (nf.tm, readback_nf ctx nf)
                      | _ ->
                          let pfn =
                            match fn.value with
                            | Const c -> PConstant c
                            | _ -> PTerm (ctx, sfn) in
                          fatal ?loc:fn.loc (No_implicit_goal_arg (pfn, PVal (ctx, ty)))) in
                (* We build the implicit application term and its type. *)
                let mode = Ctx.mode ctx in
                let idm = Modality.id mode in
                let new_sfn =
                  locate_opt fn.loc
                    (Term.App
                       ( Kinetic,
                         sfn,
                         D.zero,
                         Modality.filter_id mode D.zero,
                         Modal (idm, plus_no_lock mode, CubeOf.singleton carg) )) in
                let new_sty = tyof_app cods tyargs filter (CubeOf.singleton arg) in
                (* And then proceed applying to the rest of the arguments, if any. *)
                let stm, sty =
                  match args with
                  | _ :: _ ->
                      let args =
                        List.map
                          (fun (l, x) ->
                            (l, { value = Some x.value; loc = x.loc }, locate_opt None `Explicit))
                          args in
                      synth_apps ctx new_sfn new_sty { value = Synth fn.value; loc = fn.loc } args
                  | _ -> (new_sfn.value, new_sty) in
                (* Then we have to check that the resulting type of the whole application agrees with the one we're checking against. *)
                match equal_val ctx sty ty with
                | Ok () -> realize status stm
                | Error why ->
                    fatal
                      (Unequal_synthesized_type
                         { got = PVal (ctx, sty); expected = PVal (ctx, ty); which = None; why }))
            | Neq, _ ->
                fatal ?loc:fn.loc (Dimension_mismatch ("ImplicitApp", CubeOf.dim doms, D.zero))
            | _, Neq -> fatal ?loc:fn.loc (Anomaly "modal implicit applications not allowed"))
        | _ -> fatal ?loc:fn.loc (Applying_nonfunction_nontype (PTerm (ctx, sfn), PVal (ctx, sty))))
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

(* Check an application of a constructor, against a datatype having that constructor or (by eta-expansion) against a function-type. *)
and check_constr : type mode a b s.
    (mode, b, s) status ->
    (mode, a, b) Ctx.t ->
    (* The location of the entire constructor application, used for eta-expansion. *)
    Asai.Range.t option ->
    Constr.label located ->
    (a check located * [ `Implicit | `Explicit ] located) list ->
    (mode, kinetic) value ->
    (mode, b, s) term =
 fun status ctx loc { value = (constr, suffix) as label; loc = constr_loc } args ty ->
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
      | Some (Dataconstr { intrinsic; ty = constr_ty; _ } as dataconstr) ->
          (* If the constructor is higher-dimensional, the suffix supplied by the user represents an insertion of its intrinsic dimension into the dimension of the datatype. *)
          let (Ins_of (type s i) (constr_ins : (mn, s, i) insertion)) =
            insertion_of_suffix dim intrinsic suffix
            <|> Wrong_dimension_of_constructor
                  { label; data = phead name; intrinsic; used_at = dim } in
          (* We recover the constructor's arity from the pi-depth of its stored function-type, to drive the conversion of the instantiation arguments below. *)
          let (Wrap lgth) = pi_arity constr_ty in
          (* To typecheck a higher-dimensional instance of our constructor constr at the datatype, all the instantiation arguments must also be applications of lower-dimensional versions of that same constructor.  We check this, and extract the arguments of those lower-dimensional constructors.  What we naturally have is a *tube of lists*, but what check_at_pi wants is a *vector of tubes*, one per constructor argument; we do the conversion with a multiple-output traversal, as in readback and equality. *)
          let tyarg_args =
            find_tyarg_args ~check_dim:"checking constr" constr constr_ins lgth tyargs
              ~wrong_arity:(fun () -> Anomaly "inst arg wrong num args in checking constr")
              ~wrong_constr:(fun ~expected got ->
                Missing_instantiation_constructor (expected, `Constr got))
              ~not_constr:(fun ~expected tm ->
                Missing_instantiation_constructor (expected, `Nonconstr (PNormal (ctx, tm)))) in
          (* Now we walk the evaluation of the constructor's function-type, checking each user-supplied argument against the current domain (instantiated at the corresponding arguments of the lower-dimensional constructors, from tyarg_args) and applying the codomain to the checked argument to continue.  The final codomain is then the constructor's output type (the datatype applied to the parameters and indices) evaluated at all the checked arguments. *)
          let out, newargs =
            check_at_pi constr ctx (cod_left_ins constr_ins)
              (force_eval_term (dataconstr_fnty "checking constr" dataconstr constr_ins))
              args tyarg_args in
          (* The last thing to do is check that this output type is the type we are checking against.  Since the constructor's function-type came from that very type, the parameters agree automatically, so this amounts to comparing the indices; thus a constructor application "checks against the parameters but synthesizes the indices" in some sense.  The output is uninstantiated, a "vertex" of the higher-dimensional type, so we instantiate it at the same arguments before comparing; this means those arguments will be unnecessarily compared against themselves, but they should always be physically (==) equal, so equality-checking will short-circuit and return instantly. *)
          let outty = instantiate_constr_output (Ctx.mode ctx) constr_ins out tyargs in
          (match equal_val ctx outty ty with
          | Ok () -> ()
          | Error why ->
              fatal
                (Unequal_synthesized_type
                   { got = PVal (ctx, outty); expected = PVal (ctx, ty); which = None; why }));
          realize status (Term.Constr (constr, constr_ins, newargs)))
  (* A constructor can also check at a function-type by eta-expansion. *)
  | Canonical (_, Pi { x; _ }, _, _) ->
      let name = locate_opt None (option_of_binder_name (top_variable x)) in
      let cube =
        match D.compare_zero (dim_variables x) with
        | Zero -> locate_opt None `Normal
        | Pos _ -> locate_opt None (`Cube (ref None)) in
      let args =
        List.fold_right
          (fun (arg, i) acc -> (locate_opt arg.loc (Weaken (arg.value, Eq)), i) :: acc)
          args
          [ (locate_opt None (Synth (Var (Top, None))), locate_opt None `Explicit) ] in
      let body = locate_opt loc (Constr ({ value = label; loc = constr_loc }, args)) in
      check status ctx
        (locate_opt loc (Lam { name; cube; implicit = `Explicit; dom = None; body }))
        ty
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
          match subtype_of ctx ety ty with
          | Ok () -> check status ctx ctm ety
          | Error why -> (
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
      match subtype_of ctx sty ty with
      | Ok () -> sval
      | Error why ->
          fatal
            (Unequal_synthesized_type
               { got = PVal (ctx, sty); expected = PVal (ctx, ty); which = None; why }))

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
  Term.Meta (meta, Kinetic)

and synth_or_check_let : type mode a b c s p.
    ?nosynth:Code.t Asai.Diagnostic.t ->
    ?synthed:((mode, kinetic) value -> unit) ->
    (mode, b, s) status ->
    (mode, a, b) Ctx.t ->
    (a, c) Raw.let_pattern located ->
    string located list located ->
    a synth located ->
    c check located ->
    ((mode, kinetic) value, p) Perhaps.t ->
    (mode, b, s) term * ((mode, kinetic) value, p) Perhaps.not =
 fun ?nosynth ?synthed status ctx pat premod v body ty ->
  (* A non-recursive let-binding can be modal, but the modality must be tangible. *)
  match Modality.of_name_tgt (Ctx.mode ctx) premod.value with
  | Error e -> modality_fatal "checking let-in" (e :> modality_error)
  | Ok (Wrap modality) -> (
      if not (Modality.tangible modality) then fatal (Intangible_modality modality);
      let (Locked (plus_lock, lctx)) = Ctx.lock ctx modality in
      (* The bound value is checked in an occurrence-analysis scope, and the resulting verdict is stored as the "dirt" of the new variable's binding, so that references to the variable from datatype constructor types can detect occurrences of currently-being-defined constants hiding in its value.  If the bound value (or its ascribed type) fails to typecheck, we record it as Failed and go on to check the body. *)
      let (tm, nf), dirt, _ =
        Positivity.scope @@ fun () ->
        (* If checking the term fails, we instead bind the variable to a failed value, so that parts of the body that need to inspect it fail silently, while the others can still be checked. *)
        Reporter.mortalize ~fallback:(fun () -> (Term.Failed Kinetic, None)) @@ fun () ->
        (* If the bound term contains no case-tree constructs, we check it as an ordinary kinetic term. *)
        if not (synth_has_case_tree v.value) then
          let sv, svty = synth Kinetic lctx v in
          let ev = eval_at (Ctx.env lctx) sv svty in
          (sv, Some { tm = ev; ty = Lazy.from_val svty })
        else
          (* Otherwise, we can allow the bound term to be a case tree, i.e. a potential term.  But in a checked "let" expression, the term being bound is a kinetic one, and must be so that its value can be put into the environment when the term is evaluated.  We deal with this by binding a *metavariable* to the bound term and then taking the value of that metavariable as the kinetic term to actually be bound.  *)
          (* First we make the metavariable.  We can only give it a name if this is a direct variable let-binding, not a tuple destructuring one. *)
          let name =
            match pat.value with
            | Let_var x -> x.value
            | Let_blank _ | Let_tuple _ -> None in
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
          let head = Live (Value.Meta { meta; env = Ctx.env lctx; ins = zero_ins D.zero }) in
          let tm =
            (* Glued evaluation: we delay evaluating the term until it's needed. *)
            Neu { head; args = Emp; value = lazy_eval (Ctx.env lctx) sv; ty = Lazy.from_val svty }
          in
          (Term.Meta (meta, Kinetic), Some { tm; ty = Lazy.from_val svty }) in
      (* For a let-binding of a tuple pattern, the value M is checked exactly as for an ordinary let-binding, and the variables of the pattern are then let-bound to the corresponding projections of its value (iterated, for a nested pattern), in textual order, and the body is checked in the resulting context.  Thus M is checked and evaluated only once, while the context displays each pattern variable with its value, such as "x ≔ M .fst". *)
      let (Bound_component (type bc) ((newctx, binder) : (mode, c, bc) Ctx.t * _)) =
        match nf with
        | Some nf -> bind_let_pattern dirt modality ctx nf pat.value
        | None -> bind_failed_let_pattern modality ctx pat.value in
      let total body = Term.Let { modality; plus_lock; tm; binder; body } in
      (* Now we update the status of the original constant being checked *)
      let status : (mode, bc, s) status =
        match status with
        | Potential (c, args, hyp) -> Potential (c, args, fun body -> hyp (total body))
        | Kinetic -> Kinetic in
      (* And synthesize or check the body in the extended context. *)
      Annotate.ctx status newctx body;
      match (ty, body) with
      | Some ty, _ -> (total (check status newctx body ty), Not_some)
      | None, { value = Synth body; loc } ->
          (* The type of the body is the type of the entire let-binding, so we pass in the ?synthed callback. *)
          let sbody, sbodyty = synth ?synthed status newctx { value = body; loc } in
          (total sbody, Not_none sbodyty)
      | None, _ -> fatal_or nosynth (Nonsynthesizing "let-expression without synthesizing body"))

(* Compile a raw tuple pattern into a checked one. *)
and bind_let_pattern : type dom modality mode a b c.
    Positivity.recursion ->
    (dom, modality, mode) Modality.t ->
    (mode, a, b) Ctx.t ->
    dom normal ->
    (a, c) Raw.let_pattern ->
    (dom, modality, mode, c, b) bound_component =
 fun dirt modality ctx btm pat ->
  match pat with
  | Let_var x ->
      let ctx = Ctx.ext_let ~dirt ctx modality x.value btm in
      Bound_component (ctx, Bind_var x.value)
  | Let_blank _ -> Bound_component (ctx, Bind_blank)
  | Let_tuple pat ->
      let { tm; ty } = btm in
      let ty = Lazy.force ty in
      let nonrecord () =
        let (Locked (_, lctx)) = Ctx.lock ctx modality in
        mortal ?loc:pat.loc (Tuple_pattern_at_nonrecord (PVal (lctx, ty)));
        bind_failed_let_patterns modality ctx pat.value in
      let (Bound_tuple (ctx, binder)) =
        (* The type of the term being bound must be a record type. *)
        match view_type ty "bind_let_pattern" with
        | Canonical (_, Codata { env; fields; eta = Eta; _ }, ins, tyargs) -> (
            match is_id_ins ins with
            | Some mn ->
                (* We mark the fields that get modally filtered away, which can only be bound to a dot "." (but which we don't remove, so that unlabeled components are assigned to them by position, and so that we can give a useful error if the user tries to bind them), those that will get bound by labeled fields supplied by the user (so that they can get skipped over by unlabeled user fields), and those that come after a filtered field (whose unlabeled components are then displayed with their label, since the display omits the filtered field). *)
                let rec field_in_tuple_pattern : type a c. string -> (a, c) tuple_pattern -> bool =
                 fun fld pat ->
                  match pat with
                  | Tuple_end -> false
                  | Tuple_component (label, _, rest) ->
                      Some fld = label.value || field_in_tuple_pattern fld rest
                  | Tuple_dot (label, _, rest) ->
                      Some fld = label.value || field_in_tuple_pattern fld rest in
                let dim = dim_env env in
                let _, fields =
                  Bwd.fold_left
                    (fun (filtered_before, acc)
                         (Term.CodatafieldAbwd.Entry
                            (fld, Codatafield (_, Adjunction { left; _ }, _, Lower _)) as e :
                           (_ * _ * _ * _ * has_eta) Term.CodatafieldAbwd.entry) ->
                      let (Has_filter filter) = Modality.filter left dim in
                      let filtered = Option.is_none (Modality.filter_is_trivial dim filter) in
                      ( filtered_before || filtered,
                        Bwd.Snoc
                          ( acc,
                            {
                              entry = e;
                              filtered = (if filtered then `Filtered else `Present);
                              taken =
                                (if field_in_tuple_pattern (Field.to_string fld) pat.value then
                                   `Taken
                                 else `Available);
                              filtered_before;
                            } ) ))
                    (false, Emp) fields in
                let fields = Bwd.to_list fields in
                (* Then we recurse through each component pattern. *)
                let names =
                  List.map
                    (fun { entry = Term.CodatafieldAbwd.Entry (f, _); _ } -> Field.to_string f)
                    fields in
                bind_let_patterns dirt modality ctx tm env names fields mn tyargs pat
            | None -> nonrecord ())
        | _ -> nonrecord () in
      Bound_component (ctx, Bind_tuple binder)

and bind_let_patterns : type dom modality mode a b c z m n mn.
    Positivity.recursion ->
    (dom, modality, mode) Modality.t ->
    (mode, a, b) Ctx.t ->
    (dom, kinetic) value ->
    (dom, m, z) env ->
    (* The names of all the fields of the record type *)
    string list ->
    (* The fields not yet assigned to a component *)
    (dom * z * D.zero * n * has_eta) Term.CodatafieldAbwd.entry pattern_field list ->
    (m, n, mn) D.plus ->
    (D.zero, mn, mn, dom normal) TubeOf.t ->
    (a, c) Raw.tuple_pattern located ->
    (dom, modality, mode, c, b) bound_tuple =
 fun dirt modality ctx btm env names fields mn tyargs pat ->
  let dim = dim_env env in
  (* Extract the field to which a component is assigned: the field with its label, if it has one, and otherwise the first remaining field not claimed by any labeled component of the tuple pattern, whether or not it is filtered away. *)
  let assigned_field (label : string option located) fields =
    match label.value with
    | Some name ->
        List_extra.extract
          (fun { entry = Term.CodatafieldAbwd.Entry (f, _); _ } -> Field.to_string f = name)
          fields
    | None -> List_extra.extract (fun { taken; _ } -> taken = `Available) fields in
  (* The error for a component that can't be assigned to a field.  If its label is the name of a field, then that field was already assigned to an earlier component with the same label. *)
  let unassigned (label : string option located) : Code.t =
    match label.value with
    | Some name when List.mem name names -> Duplicate_field_in_tuple name
    | _ -> Extra_field_in_tuple_pattern label.value in
  match pat.value with
  | Tuple_end ->
      (* The user gave no more fields.  Thus, any leftover fields in the record must be modally filtered away. *)
      List.iter
        (function
          | { entry = Term.CodatafieldAbwd.Entry (fld, _); filtered = `Present; _ } ->
              mortal ?loc:pat.loc (Missing_field_in_tuple_pattern (Field.to_string fld))
          | _ -> ())
        fields;
      Bound_tuple (ctx, Bind_end)
  | Tuple_dot (label, loc, rest) -> (
      let loc =
        match label.loc with
        | Some _ -> label.loc
        | None -> loc in
      let rest = locate_opt pat.loc rest in
      (* A dot binds nothing, but must be assigned to a field that is filtered away. *)
      match assigned_field label fields with
      | None, fields ->
          mortal ?loc (unassigned label);
          bind_let_patterns dirt modality ctx btm env names fields mn tyargs rest
      | Some { filtered = `Filtered; _ }, fields ->
          bind_let_patterns dirt modality ctx btm env names fields mn tyargs rest
      | Some { entry = Entry (field, _); filtered = `Present; _ }, fields ->
          mortal ?loc (Dot_for_existing_field (Field.to_string field));
          bind_let_patterns dirt modality ctx btm env names fields mn tyargs rest)
  | Tuple_component (label, comp, rest) -> (
      let loc =
        match (label.loc, comp) with
        | Some _, _ -> label.loc
        | None, Let_var x -> x.loc
        | None, Let_blank loc -> loc
        | None, Let_tuple p -> p.loc in
      (* If this component can't be assigned a field, we report that and bind it to a failed value, going on with the rest of the pattern and the remaining fields. *)
      let failed_component fields =
        let (Bound_component (ctx, component)) = bind_failed_let_pattern modality ctx comp in
        let (Bound_tuple (ctx, rest)) =
          bind_let_patterns dirt modality ctx btm env names fields mn tyargs
            (locate_opt pat.loc rest) in
        Bound_tuple (ctx, bind_failed_field label modality component rest) in
      match assigned_field label fields with
      | None, fields ->
          mortal ?loc (unassigned label);
          failed_component fields
      | ( Some
            {
              entry = Entry (field, Codatafield (_, Adjunction { left; _ }, _, _));
              filtered = `Filtered;
              _;
            },
          fields ) -> (
          match label.value with
          | Some _ ->
              mortal ?loc (Extra_filtered_field_in_tuple (`Labeled, field, left));
              failed_component fields
          | None ->
              (* An unlabeled component assigned by position to a filtered field should have been a dot.  We report that, but then assign it to the following fields, as it was probably intended for one of them. *)
              mortal ?loc (Extra_filtered_field_in_tuple (`Unlabeled, field, left));
              bind_let_patterns dirt modality ctx btm env names fields mn tyargs pat)
      | ( Some
            {
              entry =
                Entry
                  ( field,
                    Codatafield
                      (_, (Adjunction { left; right; unit; _ } as adj), plus_lock, Lower fldty) );
              filtered = `Present;
              filtered_before;
              _;
            },
          fields ) ->
          let mode = Modality.src right in
          (* The component for an ordinary field is just the projection, but for a modal field with adjunction F ⊣ G it lives behind the lock by G, and is the projection with F of the value transported along the unit of the adjunction.  Its type is also that of the corresponding component of a tuple, as in check_field. *)
          let ty =
            Reporter.mortalize ~fallback:(fun () -> failed_type mode) @@ fun () ->
            tyof_lower_codatafield (self_values adj btm tyargs) (self_tyargs adj tyargs) field adj
              plus_lock fldty env dim mn ~key:`Nokey in
          let ty = Lazy.from_val ty in
          let tm =
            Reporter.mortalize ~fallback:(fun () -> failed mode ty) @@ fun () ->
            field_term left (act_value btm (id_deg D.zero) unit) field (ins_zero dim) in
          (* The variables are let-bound with the modality of the value composed with the right adjoint of the field's adjunction. *)
          let (Comp comp_right) = Modality.comp right in
          let cmodality = Modality.comp_out modality comp_right in
          (* As for a tuple, an unlabeled component after a filtered field is displayed with its label, since the display omits the filtered field. *)
          let label =
            match label.value with
            | None when not filtered_before -> `Unlabeled
            | _ -> `Labeled in
          let (Bound_component (ctx, component)) =
            bind_let_pattern dirt cmodality ctx { tm; ty } comp in
          let (Bound_tuple (ctx, rest)) =
            bind_let_patterns dirt modality ctx btm env names fields mn tyargs
              (locate_opt pat.loc rest) in
          Bound_tuple
            ( ctx,
              Bind_field
                { label; adj; field = `Field field; dim; comp = comp_right; component; rest } ))

(* In the case of a failed term, we have to extend the context by a bunch of variables with failed types, corresponding to all the variables bound in the pattern.  This requires recursing through the pattern again. *)
and bind_failed_let_pattern : type dom modality mode a b c.
    (dom, modality, mode) Modality.t ->
    (mode, a, b) Ctx.t ->
    (a, c) Raw.let_pattern ->
    (dom, modality, mode, c, b) bound_component =
 fun modality ctx pat ->
  match pat with
  | Let_var x ->
      let ctx = Ctx.ext_failed_let ctx modality x.value in
      Bound_component (ctx, Bind_var x.value)
  | Let_blank _ -> Bound_component (ctx, Bind_blank)
  | Let_tuple pat ->
      let (Bound_tuple (ctx, binder)) = bind_failed_let_patterns modality ctx pat.value in
      Bound_component (ctx, Bind_tuple binder)

and bind_failed_field : type dom modality mode a b c.
    string option located ->
    (dom, modality, mode) Modality.t ->
    (dom, modality, mode, a, b) Term.let_pattern ->
    (dom, modality, mode, b, c) Term.tuple_pattern ->
    (dom, modality, mode, a, c) Term.tuple_pattern =
 fun name modality component rest ->
  Bind_field
    {
      label = (if Option.is_some name.value then `Labeled else `Unlabeled);
      adj = Modalcell.id_adjunction (Modality.src modality);
      field = `Failed name.value;
      dim = D.zero;
      comp = Modality.comp_id modality;
      component;
      rest;
    }

and bind_failed_let_patterns : type dom modality mode a b c.
    (dom, modality, mode) Modality.t ->
    (mode, a, b) Ctx.t ->
    (a, c) Raw.tuple_pattern ->
    (dom, modality, mode, c, b) bound_tuple =
 fun modality ctx pat ->
  match pat with
  | Tuple_end -> Bound_tuple (ctx, Bind_end)
  | Tuple_component (name, comp, rest) ->
      let (Bound_component (ctx, component)) = bind_failed_let_pattern modality ctx comp in
      let (Bound_tuple (ctx, rest)) = bind_failed_let_patterns modality ctx rest in
      Bound_tuple (ctx, bind_failed_field name modality component rest)
  | Tuple_dot (_, _, rest) -> bind_failed_let_patterns modality ctx rest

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
  | Ext (x, modality, rty, tel), _ :: vtms -> (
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
              let local = Meta.local_name x.value in
              let meta =
                Meta.make_def (`Letrec block) mode (Ctx.raw_length ctx) (Ctx.tctx ctx) Potential
              in
              Global.add_meta ?local meta ~termctx:(readback_ctx ctx) ~tm:`Axiom ~ty:cty
                ~energy:Potential;
              (* Then we extend the context by an alias for that metavariable, and continue to the next one. *)
              let tm = eval_term (Ctx.env ctx) (Meta (meta, Kinetic)) in
              let actx =
                Ctx.ext_alias ~dirt:(dirt_of_meta meta) ctx (Modality.id mode) x.value
                  { tm; ty = Lazy.from_val ety } in
              Letrec_meta { name = x.value; meta; ty = cty }
              :: make_letrec_metas block actx tel vtms))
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
        let tm = eval_term (Ctx.env actx) (Meta (meta, Kinetic)) in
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
        let cv, recursion, _ =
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
      let tm = eval_term env (Meta (meta, Kinetic)) in
      let ty = eval_term env ty in
      let newctx =
        Ctx.ext_let ~dirt:(dirt_of_meta meta) ctx modality name { tm; ty = Lazy.from_val ty } in
      let newplus = plus_with_locks_dim plus D.zero modality in
      let (Letrec_body_ctx (bodyctx, wrap)) = letrec_body_ctx env newctx ac newplus metas in
      let v = weaken_gen (plus_no_lock mode) (Meta (meta, Kinetic)) plus in
      Letrec_body_ctx
        ( bodyctx,
          fun body ->
            Let
              {
                modality;
                plus_lock = plus_no_lock mode;
                tm = v;
                binder = Bind_var name;
                body = wrap body;
              } )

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
  | Key_clause (clauses, keyname) ->
      (* As for a key applied to a term, the bound terms to the left of a key are checked in the ambient context with locks matching the key's vertical target replaced by its vertical source.  Their values are then acted on by the key. *)
      let (Key_in_ctx (cell, Found_plus_with_locks plus_tgt)) =
        key_in_ctx "let-only key" ctx keyname in
      let (Replaced (newctx, plus_src)) =
        Ctx.replace_locks ctx (Hidden_variable `Key) plus_tgt (Modalcell.vsrc cell) in
      let (Checked_letonly_clauses (tmenv, venv, bodyctx)) =
        check_letonly_clauses newctx k clauses in
      Checked_letonly_clauses
        (Prekey { env = tmenv; cell; plus_src; plus_tgt }, prekey_env venv cell, bodyctx)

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
  | Ok (Wrap modality) ->
      if not (Modality.tangible modality) then fatal (Intangible_modality modality);
      let (Locked (plus, lbodyctx)) = Ctx.lock bodyctx modality in
      let (Letonly_type (cty, tyargs)) = check_letonly_type lbodyctx rty in
      (* The variable is a cube whose dimension n is that of its type.  Since that type is already behind the lock, n is not filtered by the modality. *)
      let n = TubeOf.out tyargs in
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
      let (ctm, args), dirt, _ =
        Positivity.scope @@ fun () -> check_letonly_term lctx (D.plus_out m m_n) tm vty in
      (* The boundary of the bound term, together with the term itself, form the cube in the environment. *)
      let venv : (mode, k, (eb, _) snoc) Value.env =
        Ext
          {
            env = venv;
            plus = m_n;
            filter = kfilter;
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
      let newbodyctx = Ctx.cube_vis bodyctx modality x newnfs in
      Checked_letonly_clauses (tmenv, venv, newbodyctx)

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
          match subtype_of ctx tyty (universe mode D.zero) with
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
      | Some (Factor mn_l) -> (
          (* The instantiation arguments that we need are the last ones applied, which come first in the tube. *)
          let args, _ = TubeOf.split (D.zero_plus mn) mn_l tyargs in
          let expected = inst ty args in
          match subtype_of ctx sty expected with
          | Ok () -> (ctm, args)
          | Error why ->
              fatal ?loc:tm.loc
                (Unequal_synthesized_type
                   { got = PVal (ctx, sty); expected = PVal (ctx, expected); which = None; why })))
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
    (Constr.label, a branch) Abwd.t ->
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
      let var_match :
          (mode, b, level * D.zero Field.t) Ctx.Ordered.lookup -> (mode, b, potential) term =
       fun (Lookup { result; value = { tm = _; ty = varty }; dirt = _; modality; insert; plus }) ->
        let (Plus_with_locks (comp, locks)) = plus in
        let lock = Locks.cod locks in
        (* For a variable match, the variable cannot be locked. *)
        match (comp, locks) with
        | Suc _, Suc _ -> fallback "discriminee is locked" (PModality lock)
        | Zero, Zero _ -> (
            if
              (* For a variable match, the window modality, if given, must be the variable's modal annotation. *)
              not (window_is_annotation ctx window_name modality)
            then fallback "window modality isn't discriminee's annotation" (PModality modality)
            else
              let (Locked (plus, lctx)) = Ctx.lock ctx modality in
              let iplus = plus_with_locks_of_plus_lock plus in
              (* For a variable match, the variable must not be let-bound to a value or be a field access variable. *)
              match result with
              | `Field (_, field) -> fallback "discriminee is record field" (PField field)
              | `Var (None, fa) ->
                  fallback "discriminee is let-bound"
                    (PTerm (lctx, Var (Index (insert, fa, modality, iplus))))
              | `Var (Some level, fa) ->
                  (* In this case we do have a valid variable match. *)
                  let index = Index (insert, fa, modality, iplus) in
                  with_loc loc (fun () ->
                      Annotate.ctx status ctx (locate_opt loc (Synth (Var ix)));
                      Annotate.ty lctx (Lazy.force varty);
                      Annotate.tm lctx (Term.Var index));
                  check_var_match status ctx level index (Lazy.force varty) modality plus brs
                    refutables highers motive loc) in
      match Ctx.lookup ctx ix with
      (* An alias isn't a variable, so it can only be matched against if its value is one. *)
      | Aliased { value; dirt; _ } -> (
          Positivity.record dirt;
          match free_variable_lookup ctx value with
          | Some found -> var_match found
          | None -> plain_fallback ())
      | Found (Lookup { result; value; dirt; _ } as found) -> (
          (* This is a use of the variable, so we record its dirt for any active occurrence-analysis scope. *)
          Positivity.record dirt;
          (* A variable let-bound to a free variable is matched like that variable. *)
          match result with
          | `Var (None, _) -> (
              match free_variable_lookup ctx value with
              | Some free -> var_match free
              | None -> var_match found)
          | `Var (Some _, _) | `Field _ -> var_match found))
  | _ -> fallback ()

(* This subroutine iterates through the branches of a non-refining match, checking them all in an appropriate context against the same motive.  Since a non-dependent match might be either checking or synthesizing, the motive can be obtained in two ways, either supplied by the caller directly, or deduced from a branch whose body synthesizes.  We abstract away from this variation by having the caller of this subroutine supply a callback (of type match_motive) that computes a motive from the list of merged branches (see merge_branches).  Since in the process it might also try synthesizing one or more of the branches, it has to also return a list of errors, a list of already-typechecked branches, and the list of branches remaining to check.  Moreover, in the case of a dependent match when the *user* has specified a dependent motive, that motive has to be specialized differently in each branch; we abstract away from that by having the callback return an abstract type which another callback can specialize in each branch. *)
and check_match_branches : type dom window mode a b bm.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    (dom, bm, kinetic) term ->
    (dom, kinetic) value ->
    (dom, window, mode) Modality.t ->
    (b, mode, window, dom, bm) plus_lock ->
    (Constr.label, a branch) Abwd.t ->
    int located option ->
    bool ref located list ->
    Asai.Range.t option ->
    (dom, window, mode, a, b) match_motive ->
    (mode, b, potential) term * (mode, kinetic) value option =
 fun status ctx tm varty window plus_lock brs i highers loc (Motive callbacks) ->
  (* We look up the type of the discriminee, which must be a datatype, without any degeneracy applied outside, and at the same dimension as its instantiation. *)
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
      check_higher_match name dim window data_constrs;
      (* The argument 'i' counts the *number* of arguments to a motive in a match that was made explicitly non-dependent as in "match x return _ _ ↦ _".  In this case, we really don't care *what* the instantiation arguments are, and we really don't care what the indices are either except to check there are the right number of them.  This is because in the non-dependent case, we are just applying a recursor to a value, so we don't need to know that the indices and instantiation arguments are variables; in the branches they will be whatever they will be, but we don't even need to *know* what they will be because the output type isn't getting refined either. *)
      (match i with
      | Some { value; loc } ->
          (* +1 for the argument belonging to the datatype itself *)
          let needed = Fwn.to_int (Vec.length indices) + 1 in
          if value <> needed then fatal ?loc (Wrong_number_of_arguments_to_motive needed)
      | None -> ());
      (* We start with a preprocesssing step that pairs each user-provided branch with the corresponding constructor information from the datatype. *)
      let user_branches = merge_branches name dim brs data_constrs in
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
          (fun branches (constr, (br : (dom, a, m) checkable_branch)) ->
            let (Ordinary_branch { xs; body; env; ty }) = ordinary_branch br in
            (* A branch for a constructor that failed to typecheck fails dependently, whether or not the user supplied it. *)
            if is_failed ty then branches |> add_ordinary_branch constr dim Failed_branch
            else
              (* Create new De-Bruijn-level variables for the pattern variables to which the constructor is applied, and add corresponding De-Bruijn-index variables to the context.  The types of those variables are the domains of the constructor's function-type, evaluated at the closure environment 'env' and the previous new variables (this is what ext_pi does, walking that pi-type).  For a higher-dimensional match, the new variables come with their boundaries in n-dimensional cubes.  We also read this branch's type indices off the residual output type. *)
              let (Ext_pi { ctx = newctx; values = newvars; normals = newnfs; annotate; comp; out })
                  =
                ext_pi ctx window dim xs (eval_term env ty) in
              let index_vals = indices_of_out "match branch" out dim (Vec.length indices) in
              let perm = id_perm in
              let status =
                make_match_status status window plus_lock tm dim motive_tm branches
                  (pbij_of_ins (ins_zero dim))
                  Unraised annotate comp None perm constr in
              (* Recurse into the "body" of the branch.  We catch errors and accumulate them so that later branches can continue to be checked and produce their own errors even if earlier ones fail, recording this branch as failed. *)
              Reporter.mortalize ~fallback:(fun () ->
                  branches |> add_ordinary_branch constr dim Failed_branch)
              @@ fun () ->
              match (body, motive) with
              (* In the synthesizing case, we might still have no motive, if all the synthesis failed.  In that case, the only reason we're going through this is to annotate the contexts of each branch. *)
              | Some body, None ->
                  Annotate.ctx status newctx body;
                  branches |> add_ordinary_branch constr dim Failed_branch
              | Some body, Some motive ->
                  let cmotive = callbacks.use motive constr dim index_vals newvars in
                  let cbody = check status newctx body cmotive in
                  branches
                  |> add_ordinary_branch constr dim
                       (Branch { raising = Unraised; annotate; comp; perm; tm = cbody })
              (* If there is no body, the user omitted this constructor, which is valid if and only if one of the pattern variables belongs to an empty type and can be refuted. *)
              | None, _ -> (
                  match empty_witness newctx newnfs with
                  | Ok tm ->
                      branches
                      |> add_ordinary_branch constr dim
                           (Branch { raising = Unraised; annotate; comp; perm; tm })
                  | Error err ->
                      Mbwd.miter (fun [ e ] -> emit e) [ err ];
                      mortal (Missing_constructor_in_match (constr, []));
                      branches |> add_ordinary_branch constr dim Failed_branch))
          branches check_branches in
      (* Finally, we check that all the abstractions used the correct symbol ↦ or ⤇ *)
      check_highers highers;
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
    (Constr.label, a branch) Abwd.t ->
    int located option ->
    bool ref located list ->
    (mode, kinetic) value ->
    Asai.Range.t option ->
    (mode, b, potential) term =
 fun status ctx tm varty window plus_lock brs i highers motive loc ->
  match check_lifted_match status ctx tm varty window plus_lock brs i highers loc with
  | Some lifted -> realize status (fst (lifted (`Nondep motive)))
  | None ->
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

(* The branches of a match for higher constructors have to agree with the values of the match on their boundaries, and to make sense of this we need to be able to apply the match to those boundaries.  When matching against a variable, we can do this by applying the constant being defined to different arguments, but for any other match we have to define a new function.  Thus, we create a metavariable whose value is an iterated abstraction, over the indices of the datatype, the boundary of an element of it, and that element, of a variable match against the latter; then we apply this metavariable to the actual discriminee along with its indices and boundary.  If the discriminee belongs to a datatype with higher constructors, we return a function that does this given a motive, returning also the type of the match. *)
and check_lifted_match : type dom window mode a b bm.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    (dom, bm, kinetic) term ->
    (dom, kinetic) value ->
    (dom, window, mode) Modality.t ->
    (b, mode, window, dom, bm) plus_lock ->
    (Constr.label, a branch) Abwd.t ->
    int located option ->
    bool ref located list ->
    Asai.Range.t option ->
    ([ `Nondep of (mode, kinetic) value
     | `Explicit of a check located * ((mode, kinetic) value -> unit) option ] ->
    (mode, b, kinetic) term * (mode, kinetic) value)
    option =
 fun status ctx tm varty window plus_lock brs i highers loc ->
  match view_type varty "check_lifted_match" with
  | Canonical (name, Data { dim; indices = Filled indices; constrs; tyfam; _ }, _, inst_args)
    when has_higher_constructors constrs -> (
      check_higher_match name dim window constrs;
      (match i with
      | Some { value; loc } ->
          let needed = Fwn.to_int (Vec.length indices) + 1 in
          if value <> needed then fatal ?loc (Wrong_number_of_arguments_to_motive needed)
      | None -> ());
      match Modality.compare_id window with
      | Neq -> fatal (Anomaly "nontrivial window in check_lifted_match")
      | Eq ->
          Some
            (fun motive ->
              (* We inform the user that this match won't be part of the current case tree, unless it is the entire value of a metavariable that was itself created because the match appeared outside a case tree, since in that case they already got a hint about that. *)
              (match status with
              | Potential (Meta (meta, _), Emp, _)
                when match Meta.sort_of meta with
                     | Some (`Bare _) -> true
                     | _ -> false -> ()
              | _ -> emit (Higher_match_outside_case_tree (phead name)));
              let mode = Ctx.mode ctx in
              let tyfam = nf_of_neu (force_eval_term tyfam) "check_lifted_match" in
              (* The type of type families over the datatype and its indices.  The domains of this iterated pi-type are those of the function we want to define, and an explicit motive belongs to it. *)
              let famty =
                eval_term (Ctx.env ctx) (motive_of_family ctx window tyfam.tm (Lazy.force tyfam.ty))
              in
              let motive, synthed =
                match motive with
                | `Nondep ty -> (`Nondep ty, None)
                | `Explicit (motive, synthed) ->
                    let cmotive = check Kinetic ctx motive famty in
                    (`Explicit (eval_term (Ctx.env ctx) cmotive), synthed) in
              (* Apply something to the indices, boundary, and discriminee. *)
              let apply fn =
                let fn = Vec.fold_left (apply_singleton_nfs window) fn indices in
                let fn = apply_singleton_tube_nfs window fn inst_args in
                apply_term fn (Modality.filter_zero window)
                  (CubeOf.singleton (eval_term (lock_env (Ctx.env ctx) plus_lock) tm)) in
              (* Now that we know the type of the match, we can pass it off to the ?synthed callback before checking any branches. *)
              let ty =
                match motive with
                | `Nondep ty -> ty
                | `Explicit motive -> apply motive in
              Option.iter (fun f -> f ty) synthed;
              let meta =
                Meta.make_def (`Bare "match") mode (Ctx.raw_length ctx) (Ctx.tctx ctx) Potential
              in
              let mty = lifted_match_type ctx famty motive in
              Global.add_meta meta ~termctx:(readback_ctx ctx) ~tm:`Axiom ~ty:mty ~energy:Potential;
              let status = Potential (Meta (meta, Ctx.env ctx), Emp, fun x -> x) in
              let cv = check_lifted_body status ctx famty motive None brs highers loc in
              Global.set_meta meta cv;
              (readback_val ctx (apply (eval_term (Ctx.env ctx) (Term.Meta (meta, Kinetic)))), ty)))
  | _ -> None

(* The type of the function defined by a lifted match: an iterated pi-type with the same domains as the type of its motive, whose codomain is the motive applied to the variables. *)
and lifted_match_type : type mode a b.
    (mode, a, b) Ctx.t ->
    (mode, kinetic) value ->
    [ `Nondep of (mode, kinetic) value | `Explicit of (mode, kinetic) value ] ->
    (mode, b, kinetic) term =
 fun ctx famty motive ->
  match view_type famty "lifted_match_type" with
  | Canonical (_, Pi { x; filter; doms; cods }, ins, tyargs) -> (
      let Eq = eq_of_ins_zero ins in
      match (D.compare_zero (BindCube.dim cods), D.compare_zero (CubeOf.dim doms)) with
      | Zero, Zero ->
          let modality = Modality.filter_modality filter in
          let newvars, newnfs = dom_vars ctx modality doms in
          let (Locked (plus, lctx)) = Ctx.lock ctx modality in
          let cdoms = CubeOf.mmap { map = (fun _ [ d ] -> readback_val lctx d) } [ doms ] in
          let cod =
            lifted_match_type (Ctx.invis ctx modality newnfs)
              (tyof_app cods tyargs filter newvars)
              (apply_lifted_motive motive filter newvars) in
          Term.Pi
            {
              x;
              filter;
              doms = Modal (modality, plus, cdoms);
              cods = CodCube.singleton (Cod (filter, cod));
            }
      | _ -> fatal (Anomaly "higher-dimensional pi-type in lifted_match_type"))
  | _ -> (
      match motive with
      | `Nondep ty | `Explicit ty -> readback_val ctx ty)

and apply_lifted_motive : type dom modality mode k.
    [ `Nondep of (mode, kinetic) value | `Explicit of (mode, kinetic) value ] ->
    (dom, modality, mode, k, D.zero) Modality.filter_dim ->
    (k, (dom, kinetic) value) CubeOf.t ->
    [ `Nondep of (mode, kinetic) value | `Explicit of (mode, kinetic) value ] =
 fun motive filter vars ->
  match motive with
  | `Nondep ty -> `Nondep ty
  | `Explicit fn -> `Explicit (apply_term fn filter vars)

(* Check the body of a lifted match, abstracting over all the variables and then matching against the last one.  The new variables are invisible to the user's branches. *)
and check_lifted_body : type mode a b.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    (mode, kinetic) value ->
    [ `Nondep of (mode, kinetic) value | `Explicit of (mode, kinetic) value ] ->
    mode normal option ->
    (Constr.label, a branch) Abwd.t ->
    bool ref located list ->
    Asai.Range.t option ->
    (mode, b, potential) term =
 fun status ctx famty motive last brs highers loc ->
  match view_type famty "check_lifted_body" with
  | Canonical (_, Pi { x; filter; doms; cods }, ins, tyargs) -> (
      let Eq = eq_of_ins_zero ins in
      let modality = Modality.filter_modality filter in
      match
        ( D.compare_zero (BindCube.dim cods),
          D.compare_zero (CubeOf.dim doms),
          Modality.compare_id modality )
      with
      | Zero, Zero, Eq ->
          let newvars, newnfs = dom_vars ctx modality doms in
          let newctx = Ctx.invis ctx modality newnfs in
          let nfs = CubeOf.mmap { map = (fun _ [ v ] -> Binding.value v) } [ newnfs ] in
          let (Potential (head, args, hyp)) = status in
          let newstatus =
            Potential
              ( head,
                Snoc (args, Arg (filter, nfs, ins_zero D.zero)),
                fun tm -> hyp (Lam (x, D.zero, filter, tm)) ) in
          Term.Lam
            ( x,
              D.zero,
              filter,
              check_lifted_body newstatus newctx
                (tyof_app cods tyargs filter newvars)
                (apply_lifted_motive motive filter newvars)
                (Some (CubeOf.find_top nfs))
                brs highers loc )
      | _ -> fatal (Anomaly "invalid pi-type in check_lifted_body"))
  | _ -> (
      let (`Nondep goal | `Explicit goal) = motive in
      let last = last <|> Anomaly "no variables in check_lifted_body" in
      match free_variable_lookup ctx last with
      | Some (Lookup { result = `Var (Some level, fa); value; dirt = _; modality; insert; plus })
        -> (
          let (Plus_with_locks (comp, locks)) = plus in
          match (comp, locks) with
          | Zero, Zero _ ->
              let (Locked (plus, _)) = Ctx.lock ctx modality in
              let index = Index (insert, fa, modality, plus_with_locks_of_plus_lock plus) in
              check_var_match status ctx level index (Lazy.force value.ty) modality plus brs None
                highers goal loc
          | _ -> fatal (Anomaly "locked variable in check_lifted_body"))
      | _ -> fatal (Anomaly "variable not found in check_lifted_body"))

(* Try to synthesize a type from all the branches.  If any succeed, check the remaining branches against that synthesized type. *)
and synth_nondep_match : type mode a b.
    ?synthed:((mode, kinetic) value -> unit) ->
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    a synth located ->
    string located list located option ->
    (Constr.label, a branch) Abwd.t ->
    bool ref located list ->
    int located option ->
    (mode, b, potential) term * (mode, kinetic) value =
 fun ?synthed status ctx tm window_name brs highers i ->
  (* First we synthesize the discriminee.  If that fails, we give up completely, as we don't even have a context in which to try synthesizing the branches. *)
  match get_window (Ctx.mode ctx) window_name with
  | Wrap (type dom window) (window : (dom, window, mode) Modality.t) -> (
      let (Locked (plus_lock, lctx)) = Ctx.lock ctx window in
      let (tm, varty), loc = (synth Kinetic lctx tm, tm.loc) in
      if Option.is_some (check_lifted_match status ctx tm varty window plus_lock brs i highers loc)
      then fatal (Nonsynthesizing "match on a datatype with higher constructors, without a motive");
      (* Now we define the callback that will try to synthesize a motive from one of the branches. *)
      let get : type m.
          m D.t ->
          (Constr.t * (dom, a, m) checkable_branch) list ->
          (dom, kinetic) lazy_eval ->
          (mode, kinetic) value option
          * (mode, b, m) Term.branches Constr.Map.t
          * (Constr.t * (dom, a, m) checkable_branch) list =
       fun dim user_branches _ ->
        (* We split the branches into the synthesizing and non-synthesizing ones. *)
        let synth_branches, check_branches =
          List.partition_map
            (fun (c, cb) ->
              let (Ordinary_branch { xs; body; env; ty }) = ordinary_branch cb in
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
              (motive, branches |> add_ordinary_branch constr dim Failed_branch, brs)
          | (constr, (Synthable_branch { xs; body; env; ty } : (dom, a, m) synthable_branch)) :: brs
            ->
              (* This is the same preprocessing that's done for checking branches in check_match_branches. *)
              let (Ext_pi { ctx = newctx; annotate; comp; _ }) =
                ext_pi ctx window dim xs (eval_term env ty) in
              let perm = id_perm in
              let status =
                make_match_status status window plus_lock tm dim `Nondep Constr.Map.empty
                  (pbij_of_ins (ins_zero dim))
                  Unraised annotate comp None perm constr in
              Annotate.ctx status newctx (locate_opt body.loc (Synth body.value));
              (* Trap errors and accumulate them, recording this branch as failed and going on to look for other synthesizing branches. *)
              Reporter.mortalize ~fallback:(fun () ->
                  let motive, branches, brs = find_synthing_branch brs in
                  (motive, branches |> add_ordinary_branch constr dim Failed_branch, brs))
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
                add_ordinary_branch constr dim
                  (Branch { raising = Unraised; annotate; comp; perm; tm = sbr })
                  Constr.Map.empty,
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
              ( c,
                Checkable_branch
                  { xs; body; pbij = pbij_of_ins (ins_zero dim); env; raising = Unraised; ty } )
              :: cbs)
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
    (Constr.label, a branch) Abwd.t ->
    bool ref located list ->
    a check located ->
    (mode, b, potential) term * (mode, kinetic) value =
 fun ?synthed status ctx tm window_name brs highers motive ->
  (* We synthesize the type of the discriminee, which must be a datatype, without any degeneracy applied outside, and at the same dimension as its instantiation. *)
  match get_window (Ctx.mode ctx) window_name with
  | Wrap window -> (
      let (Locked (plus_lock, lctx)) = Ctx.lock ctx window in
      let (tm, varty), loc = (synth Kinetic lctx tm, tm.loc) in
      match check_lifted_match status ctx tm varty window plus_lock brs None highers loc with
      | Some lifted ->
          let tm, ty = lifted (`Explicit (motive, synthed)) in
          (realize status tm, ty)
      | None -> (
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
                                     ins_zero (dom_sface fa),
                                     List.map
                                       (fun (Value.Modal (mu, s)) ->
                                         let (Filter_sface (fb, mu')) =
                                           Modality.filter_sface mu fa in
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
          | Some result_ty -> (result, result_ty)))

(* Check a match against a well-behaved variable, which can only appear in a case tree and refines not only the goal but the context (possibly with permutation).  This duplicates some of the code from check_match_branches, but it is doing so many other things as well that I haven't tried to unify them. *)
and check_var_match : type dom modality mode a b bm.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    level ->
    (dom, bm) index ->
    (dom, kinetic) value ->
    (dom, modality, mode) Modality.t ->
    (b, mode, modality, dom, bm) plus_lock ->
    (Constr.label, a branch) Abwd.t ->
    a refutables option ->
    bool ref located list ->
    (mode, kinetic) value ->
    Asai.Range.t option ->
    (mode, b, potential) term =
 fun status ctx level index varty window plus brs refutables highers motive loc ->
  (* We look up the type of the discriminee, which must be a datatype, without any degeneracy applied outside, and at the same dimension as its instantiation. *)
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
      check_higher_match name dim window data_constrs;
      let tyfam = nf_of_neu (force_eval_term tyfam) "check_var_match" in
      (* In our simple version of pattern-matching against a variable, the "indices" and all their boundaries must be distinct free variables with no degeneracies, so that in the branch for each constructor they can be set equal to the computed value of that index for that constructor (and in which they cannot occur).  This is a special case of the unification algorithm described in CDP "Pattern-matching without K" where the only allowed rule is "Solution".  Later we can try to enhance it with their full unification algorithm, at least for non-higher datatypes.  In addition, for a higher-dimensional match, the instantiation arguments must also all be distinct variables, distinct from the indices.  If any of these conditions fail, we raise an exception, catch it, emit a hint, and revert to doing a non-dependent match. *)
      let seen = Hashtbl.create 10 in
      let exception Wont_refine of string * printable option in
      let is_fresh (x : dom normal) =
        match fresh_variable window seen x with
        | Ok level -> level
        | Error msg ->
            let (Locked (_, lctx)) = Ctx.lock ctx window in
            raise_notrace (Wont_refine (msg, Some (PNormal (lctx, x)))) in
      match
        try
          (* Check the indices and instantiations, as descibed above. *)
          let index_vars =
            Vec.mmap
              (fun [ tm ] -> CubeOf.mmap { map = (fun _ [ x ] -> is_fresh x) } [ tm ])
              [ var_indices ] in
          let inst_vars = TubeOf.mmap { map = (fun _ [ x ] -> is_fresh x) } [ inst_args ] in
          (* Now we also check that none of these free variables occur in the parameters.  This also ensures that they can't appear in the output indices of any of the constructors, since it means the datatype (with parameters but without indices) does not depend on those variables at all.  We do this by altering the context to replace all these level variables with unknowns and doing a readback of the pre-indices type family into that context.  If the readback encounters one of the missing level variables, it fails with No_such_level; above we catch that, emit a hint, and fall back to matching against a term. *)
          let ctx_noindices = Ctx.forget_levels ctx (Hashtbl.mem seen) in
          let (Locked (_, ctx_noindices)) = Ctx.lock ctx_noindices window in
          Reporter.try_with ~fatal:(fun d ->
              match d.message with
              | No_such_level _ -> Error ("index variable occurs in parameter", None)
              | _ -> fatal_diagnostic d)
          @@ fun () ->
          ignore (readback_nf ctx_noindices tyfam);
          (* If none of that raised any errors, we pass the index check and return the index and instantiation variables. *)
          Ok (index_vars, inst_vars)
        with Wont_refine (msg, x) -> Error (msg, x)
      with
      | Error (msg, x) ->
          (* If we failed the index check, we emit a hint and proceed to check the match non-dependently. *)
          emit (Code.Matching_wont_refine (msg, x));
          check_nondep_match status ctx (Term.Var index) varty window plus brs None highers motive
            loc
      | Ok (index_vars, inst_vars) ->
          (* If all of those checks succeed, we continue on the path of a variable match. *)
          let constr_vars = TubeOf.plus_cube inst_vars (CubeOf.singleton level) in
          (* We start with a preprocesssing step that pairs each user-provided branch with the corresponding constructor information from the datatype. *)
          let user_branches = merge_branches name dim brs data_constrs in
          (* Typecheck one branch.  If the constructor is higher-dimensional, then in general we do this in a context degenerated by the remaining dimensions r of the partial bijection.  In this case the discriminee has also become a cube variable of a larger dimension n, and there is an insertion of the dimension of the constructor into n. *)
          let check_branch : type r br n s i x ix c ac.
              (r, b, br, mode) raising ->
              (m, s, i, r) pbij ->
              (mode, a, br) Ctx.t ->
              (* The head and arguments of this status belong to the raised context, but its hypothesizing function expects a term in the original one. *)
              (mode, b, potential) status ->
              (n, s, i) insertion ->
              constr_vars:(n, level) CubeOf.t ->
              index_vars:((n, level) CubeOf.t, ij) Vec.t ->
              (dom, n, x) env ->
              (i, x, ix, dom) raising ->
              (dom, ix, kinetic) term ->
              (a, c, ac) Patternvars.t ->
              ac check located option ->
              (mode, kinetic) value ->
              Constr.t ->
              (mode, b, m) Term.branches Constr.Map.t ->
              (mode, b, m) Term.branches Constr.Map.t =
           fun raising pbij ctx status ins ~constr_vars ~index_vars env constr_raising ty xs body
               motive constr branches ->
            (* Create new level variables for the pattern variables to which the constructor is applied, and add corresponding index variables to the context.  The types of those variables are the domains of the constructor's function-type, evaluated at an environment computed from the closure environment 'env' and the previous new variables (this is what ext_pi does, walking that pi-type).  For a higher-dimensional match, the new variables come with their boundaries, as cubes of the result dimension s. *)
            let s = cod_left_ins ins in
            let (Ext_pi
                   { ctx = newctx; values = newvars; normals = newnfs; annotate; comp; out = _ }) =
              ext_pi ctx window s xs (eval_term (dataconstr_env env ins constr_raising) ty) in
            (* Assemble a term consisting of the constructor applied to the new variables.  Its boundary, consisting of lower-dimensional versions of the constructor and of the declared boundary of the constructor itself, and the values of the indices for the new term, can then be read off from its type. *)
            let constr_nf = constr_normal constr env ins constr_raising ty newvars in
            match view_type (Lazy.force constr_nf.ty) "check_var_match (inner)" with
            | Canonical
                (_, Data { dim = constrdim; indices = Filled indices; _ }, constr_ins, constr_args)
              -> (
                let Eq = eq_of_ins_zero constr_ins in
                match
                  ( D.compare constrdim (CubeOf.dim constr_vars),
                    Fwn.compare (Vec.length index_vars) (Vec.length indices) )
                with
                | Neq, _ -> fatal (Anomaly "created datatype has wrong dimension")
                | _, Neq -> fatal (Anomaly "created datatype has wrong number of indices")
                | Eq, Eq -> (
                    (* The values being bound live at the domain mode of the window modality.  We make a hashtable associating all the variables being replaced to the corresponding normals. *)
                    let ctxmode = Modality.src window in
                    let new_vals = Hashtbl.create 10 in
                    CubeOf.miter
                      { it = (fun _ [ v; c ] -> Hashtbl.add new_vals v c) }
                      [ constr_vars; TubeOf.plus_cube constr_args (CubeOf.singleton constr_nf) ];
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
                            branches pbij raising annotate comp
                            (Some (oldctx, newctx))
                            checked_perm constr in
                        (* Finally, we typecheck the "body" of the branch, if the user supplied one. *)
                        match body with
                        | Some body ->
                            (* We catch and accumulate errors so that later branches can continue to be checked and produce their own errors even if earlier ones fail, recording this branch as failed. *)
                            Reporter.mortalize ~fallback:(fun () ->
                                branches |> add_branch constr pbij Failed_branch)
                            @@ fun () ->
                            let branch = check status newctx body newty in
                            branches
                            |> add_branch constr pbij
                                 (Branch
                                    { raising; annotate; comp; perm = checked_perm; tm = branch })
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
                                          let (Locked (plus_lock, wctx)) = Ctx.lock newctx window in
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
                                                    (Snoc (errs, Nonrefutable_modal_variable window))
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
                                |> add_branch constr pbij
                                     (Branch { raising; annotate; comp; perm = checked_perm; tm })
                            | Error err ->
                                Mbwd.miter (fun [ e ] -> emit e) [ err ];
                                mortal
                                  (Missing_constructor_in_match (Constr.label_of_pbij constr pbij));
                                branches |> add_branch constr pbij Failed_branch))))
            | _ -> fatal (Anomaly "created datatype is not a datatype with all its indices") in
          (* We now iterate through the constructors, typechecking the corresponding branches and inserting them in the match tree. *)
          let branches =
            List.fold_left
              (fun branches
                   ( constr,
                     (Checkable_branch { xs; body; pbij; env; raising = constr_raising; ty } :
                       (dom, a, m) checkable_branch) ) ->
                (* A branch for a constructor that failed to typecheck fails dependently, whether or not the user supplied it. *)
                if is_failed ty then branches |> add_branch constr pbij Failed_branch
                else
                  let r = remaining pbij in
                  let (Pbij (fins, fshuf)) = pbij in
                  match D.compare_zero r with
                  | Zero ->
                      let Eq = eq_of_zero_shuffle fshuf in
                      check_branch Unraised pbij ctx status fins ~constr_vars ~index_vars env
                        constr_raising ty xs body motive constr branches
                  | Pos _ -> (
                      let (Potential (head, args, hyp)) = status in
                      let partial_match =
                        Term.Match
                          {
                            window;
                            plus_lock = plus;
                            tm = Term.Var index;
                            dim;
                            motive = `Implicit;
                            branches;
                            display = None;
                          } in
                      (* The branch must have the correct boundary, as determined by the values of this very match on the boundary of the constructor.  Thus, we temporarily define the current constant using the branches we have so far, which include all those for the constructors declared earlier. *)
                      run_with_definition head (hyp partial_match) @@ fun () ->
                      (* We degenerate the context, the discriminee, and the match itself, regarded as an element of the motive.  The type of the latter is then the degenerated motive instantiated at the lower-dimensional versions of the match. *)
                      let (Degctx (plusmap, dctx, degenv)) = degctx ctx r in
                      let lctx = Ctx.lock_to ctx window plus in
                      let dtm =
                        degenerate_normal lctx (lock_env degenv plus)
                          { tm = eval_term (Ctx.env lctx) (Var index); ty = Lazy.from_val varty }
                      in
                      let goal =
                        degenerate_normal ctx degenv
                          {
                            tm =
                              Neu
                                {
                                  head = Live (head_of_potential head);
                                  args;
                                  value = lazy_eval (Ctx.env ctx) partial_match;
                                  ty = Lazy.from_val motive;
                                };
                            ty = Lazy.from_val motive;
                          } in
                      let dhead, dargs = degenerate_spine ctx degenv head args in
                      match view_type (Lazy.force dtm.ty) "check_var_match (degenerated)" with
                      | Canonical
                          ( _,
                            Data { dim = ddim; indices = Filled dindices; constrs; _ },
                            dins,
                            dargs' ) -> (
                          let Eq = eq_of_ins_zero dins in
                          let (Plus rm) = D.plus dim in
                          let (Dataconstr
                                 { env; raising = constr_raising; ty; intrinsic; fntys = _ }) =
                            Abwd.find_opt constr constrs
                            <|> Anomaly "missing constructor in degenerated datatype" in
                          match
                            ( D.compare ddim (D.plus_out r rm),
                              D.compare intrinsic (cod_pbij pbij),
                              Fwn.compare (Vec.length dindices) (Vec.length var_indices) )
                          with
                          | Eq, Eq, Eq ->
                              (* The degenerated discriminee and its boundary and indices are again distinct free variables. *)
                              let seen = Hashtbl.create 10 in
                              let level x =
                                match fresh_variable window seen x with
                                | Ok level -> level
                                | Error msg -> fatal (Anomaly ("degenerated match: " ^ msg)) in
                              let index_vars =
                                Vec.mmap
                                  (fun [ tm ] ->
                                    CubeOf.mmap { map = (fun _ [ x ] -> level x) } [ tm ])
                                  [ dindices ] in
                              let constr_vars =
                                CubeOf.mmap
                                  { map = (fun _ [ x ] -> level x) }
                                  [ TubeOf.plus_cube dargs' (CubeOf.singleton dtm) ] in
                              check_branch (Raised plusmap) pbij dctx
                                (Potential (dhead, dargs, hyp))
                                (ins_plus_of_pbij fins fshuf rm) ~constr_vars ~index_vars env
                                constr_raising ty xs body (Lazy.force goal.ty) constr branches
                          | _ -> fatal (Anomaly "dimension mismatch in degenerated match"))
                      | _ -> fatal (Anomaly "degenerated datatype is not a datatype")))
              Constr.Map.empty user_branches in
          check_highers highers;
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

(* Check a match against a tuple pattern, "match x [ (a, b) ↦ body ]".  Like a match against a datatype with one constructor whose arguments are the fields, it binds a new free variable for each field.  But unlike a match against a higher-dimensional datatype, a split of a higher-dimensional discriminee doesn't split its boundary, which behaves like a parameter of the record type rather than an index: the new variables are still ordinary variables, whose types are instantiated at the projections of the boundary.  So a split is always zero-dimensional, and never makes a ⤇ valid (see check_highers).  It refines under the same conditions as a match against a datatype (see check_implicit_match): if the discriminee x is an unlocked free variable, not let-bound or a record field, with the window modality (if given) being its annotation, we split it into its fields (see check_split_var).  Otherwise, nothing is refined: the body is checked against the same goal, with the new variables unrelated to the discriminee, as for a match against a datatype with a discriminee that isn't a variable.  In this case we emit a hint (unless the match was explicitly non-dependent), since the user may have expected the variables to be the fields of the discriminee, as they are in a let-binding of a tuple pattern. *)
and check_split : type mode a c ac b.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    a synth located ->
    string located list located option ->
    (string option located * [ `Var | `Dot ]) list ->
    (a, c, ac) Raw.Patternvars.t located ->
    ac check located ->
    [ `Implicit | `Nondep ] ->
    bool ref located list ->
    (mode, kinetic) value ->
    (mode, b, potential) term =
 fun status ctx tm window labels xs body sort highers motive ->
  let unrefined reason =
    Option.iter (emit ?loc:tm.loc) reason;
    let (Wrap window) = get_window (Ctx.mode ctx) window in
    let prepared = prepare_split ctx window tm labels xs in
    let ctm, Not_some = check_or_synth_split_unrefined status ctx body prepared (Some motive) in
    ctm in
  let wont_refine reason = unrefined (Some (Split_wont_refine reason)) in
  let result =
    match (tm.value, sort) with
    | _, `Nondep -> unrefined None
    | Var ix, `Implicit -> (
        let var_split :
            (mode, b, level * D.zero Field.t) Ctx.Ordered.lookup -> (mode, b, potential) term =
         fun (Lookup { result; modality; plus = Plus_with_locks (comp, locks); _ }) ->
          match (comp, locks, result) with
          | Suc _, Suc _, _ -> wont_refine "discriminee is locked"
          (* The window of the split is the annotation of the variable, so the window modality, if given, must be that annotation. *)
          | Zero, Zero _, _ when not (window_is_annotation ctx window modality) ->
              wont_refine "window modality isn't discriminee's annotation"
          | Zero, Zero _, `Field _ -> wont_refine "discriminee is record field"
          | Zero, Zero _, `Var (None, _) -> wont_refine "discriminee is let-bound"
          | Zero, Zero _, `Var (Some level, _) ->
              check_split_var status ctx tm modality level labels xs body motive in
        (* As for a match, a variable let-bound to a free variable is split like that variable (see free_variable_lookup). *)
        match Ctx.lookup ctx ix with
        | Aliased { value; _ } -> (
            match free_variable_lookup ctx value with
            | Some found -> var_split found
            | None -> wont_refine "discriminee is let-bound")
        | Found (Lookup { result = `Var (None, _); value; _ } as found) -> (
            match free_variable_lookup ctx value with
            | Some free -> var_split free
            | None -> var_split found)
        | Found found -> var_split found)
    | _, `Implicit -> wont_refine "discriminee is not a variable" in
  check_highers highers;
  result

(* Split a free variable belonging to a record type, which has passed the conditions in check_split, rebinding it to the tuple of the new variables, which replaces it everywhere, so that further matches against those variables can refine the context and the goal.  The faces of its boundary aren't split, but if they are faces of the same cube variable as the discriminee they may have to be rebound to new variables (see split_boundary_ctx).  The fields can be arbitrary. *)
and check_split_var : type mode dom window a c ac b.
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    a synth located ->
    (dom, window, mode) Modality.t ->
    level ->
    (string option located * [ `Var | `Dot ]) list ->
    (a, c, ac) Raw.Patternvars.t located ->
    ac check located ->
    (mode, kinetic) value ->
    (mode, b, potential) term =
 fun status ctx tm window level labels xs body motive ->
  let (Prepared_split
         {
           window;
           plus_lock;
           tm = ctm;
           m;
           mn;
           faces;
           env;
           sfields;
           motive_dom = _;
           xs;
           perm;
           field_names;
           field_labels;
         }) =
    prepare_split ctx window tm labels xs in
  let new_vals = Hashtbl.create 10 in
  (* If necessary, we first bind new variables for faces of the boundary in the same cube as the discriminee. *)
  let (Split_boundary_ctx { ctx = bctx; boundary; faces }) =
    split_boundary_ctx ctx window plus_lock level faces new_vals in
  (* We bind the new variables, and rebind the discriminee to their tuple. *)
  let (Ext_field_vars { ctx = newctx; values; annotate; comp }) =
    ext_field_vars bctx window env m mn faces Emp xs sfields field_names field_labels in
  let newctx = Ctx.permute_raw newctx perm in
  Hashtbl.add new_vals level { tm = field_tuple m values; ty = (CubeOf.find_top faces).ty };
  match Bindsome.bind_some (Modality.src window, new_vals) newctx with
  | None -> fatal ?loc:tm.loc (Anomaly "no consistent permutation of context")
  | Bind_some { checked_perm; oldctx; newctx } ->
      let newty = eval_term (Ctx.env newctx) (readback_val oldctx motive) in
      let status, split =
        split_status_and_term window plus_lock ctm m boundary annotate comp checked_perm None status
          (Some (oldctx, newctx)) in
      (* If the body fails, its error is reported as mortal and the body becomes a failed term, so that the caller's check_highers still runs. *)
      split
        ( Reporter.mortalize ~fallback:(fun () -> Term.Failed Potential) @@ fun () ->
          check status newctx body newty )

(* A split that doesn't refine anything, once its discriminee has been synthesized (see prepare_split).  The new variables are free, as always, and the body is checked in the context extended by them against the same type, or synthesizes a type that mustn't depend on them. *)
and check_or_synth_split_unrefined : type mode a ac b p.
    ?synthed:((mode, kinetic) value -> unit) ->
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    ac check located ->
    (mode, a, ac, b) prepared_split ->
    ((mode, kinetic) value, p) Perhaps.t ->
    (mode, b, potential) term * ((mode, kinetic) value, p) Perhaps.not =
 fun ?synthed status ctx body
     (Prepared_split
        {
          window;
          plus_lock;
          tm;
          m;
          mn;
          faces;
          env;
          sfields;
          xs;
          perm;
          field_names;
          field_labels;
          motive_dom = _;
        }) ty ->
  let (Ext_field_vars { ctx = newctx; values = _; annotate; comp }) =
    ext_field_vars ctx window env m mn faces Emp xs sfields field_names field_labels in
  let newctx = Ctx.permute_raw newctx perm in
  let status, split =
    split_status_and_term window plus_lock tm m No_boundary annotate comp id_perm None status None
  in
  (* Now we check or synthesize the body in the context extended by its new variables. *)
  let tm, (ty : ((mode, kinetic) value, p) Perhaps.not) =
    match (ty, body) with
    (* When checking, a failing body becomes a failed term, its error reported as mortal, so that the caller's check_highers still runs.  When synthesizing we can't do this, since the type of the match is that of the body. *)
    | Some ty, _ ->
        ( ( Reporter.mortalize ~fallback:(fun () -> Term.Failed Potential) @@ fun () ->
            check status newctx body ty ),
          Not_some )
    | None, { value = Synth sbody; loc } ->
        (* A synthesized type is only valid for the whole match if it doesn't depend on the new variables, which we check by reading it back into the original context as soon as it is known, as for a synthesizing branch of a match against a datatype (see synth_nondep_match). *)
        let synthed sty =
          ( Reporter.try_with ~fatal:(fun d ->
                match d.message with
                | No_such_level _ ->
                    fatal ?loc:d.explanation.loc
                      (Invalid_synthesized_type
                         ("synthesizing body of match against a tuple pattern", PVal (newctx, sty)))
                | _ -> fatal_diagnostic d)
          @@ fun () -> ignore (readback_val ctx sty) );
          Option.iter (fun f -> f sty) synthed in
        let sbody, sty = synth ~synthed status newctx { value = sbody; loc } in
        (sbody, Not_none sty)
    | None, _ -> fatal (Nonsynthesizing "match against a tuple pattern with nonsynthesizing body")
  in
  (split tm, ty)

(* Update the status for a split, given the data of its single branch and its body, and also return a function that builds the final split after the body is checked. *)
and split_status_and_term : type mode dom window a aw a2 m annotations b ab c x y z.
    (dom, window, mode) Modality.t ->
    (a, mode, window, dom, aw) plus_lock ->
    (dom, aw, kinetic) term ->
    m D.t ->
    (dom, window, aw, a, a2) Term.split_boundary ->
    (mode, annotations, mode, mode, b, mode) SplitAnnotate.fwd_t ->
    (mode, b, mode, a2, unit, ab) Tctx.bcomp ->
    (c, ab) permute ->
    (mode, a, kinetic) term option ->
    (mode, a, potential) status ->
    ((mode, x, z) Ctx.t * (mode, y, z) Ctx.t) option ->
    (mode, c, potential) status * ((mode, c, potential) term -> (mode, a, potential) term) =
 fun window plus_lock tm dim boundary annotate comp perm motive status eval_readback ->
  let split body =
    Term.Split { window; plus_lock; tm; dim; boundary; annotate; comp; perm; body; motive } in
  (rebase_status status eval_readback split, split)

(* Synthesize a match against a tuple pattern with an explicit motive, "match x return y ↦ P [ (a, b) ↦ body ]".  As for a match against a datatype with an explicit motive, the discriminee can be any term, synthesized under the window modality if one is given and otherwise the identity, and nothing in the context is refined.  The motive is a type family over the type of the discriminee: since the boundary of a record type behaves like a parameter rather than an index, the motive doesn't abstract over it, even if the discriminee is higher-dimensional.  The body is checked against the motive applied to the tuple of the new variables, and the match synthesizes the motive applied to the discriminee. *)
and synth_dep_split : type mode a c ac b.
    ?synthed:((mode, kinetic) value -> unit) ->
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    a synth located ->
    string located list located option ->
    (string option located * [ `Var | `Dot ]) list ->
    (a, c, ac) Raw.Patternvars.t located ->
    ac check located ->
    bool ref located list ->
    a check located ->
    (mode, b, potential) term * (mode, kinetic) value =
 fun ?synthed status ctx tm window_name labels xs body highers motive ->
  let (Wrap window) = get_window (Ctx.mode ctx) window_name in
  let (Prepared_split
         {
           window;
           plus_lock;
           tm = ctm;
           m;
           mn;
           faces;
           env;
           sfields;
           motive_dom;
           xs;
           perm;
           field_names;
           field_labels;
         }) =
    prepare_split ctx window tm labels xs in
  (* The motive is a type family over the (instantiated) type of the discriminee, annotated by the window. *)
  let filter = Modality.filter_zero window in
  let disc = CubeOf.find_top faces in
  let motivety =
    Term.Pi
      {
        x = singleton_variables D.zero (`Anon (View.hints_of_ty (Lazy.force disc.ty)));
        filter;
        doms = Modal (window, plus_lock, CubeOf.singleton (Lazy.force motive_dom));
        cods = CodCube.singleton (Cod (filter, UU (Ctx.mode ctx, D.zero)));
      } in
  let cmotive = check Kinetic ctx motive (eval_term (Ctx.env ctx) motivety) in
  let emotive = eval_term (Ctx.env ctx) cmotive in
  let result_ty = apply_term emotive filter (CubeOf.singleton disc.tm) in
  Option.iter (fun f -> f result_ty) synthed;
  let (Ext_field_vars { ctx = newctx; values; annotate; comp }) =
    ext_field_vars ctx window env m mn faces Emp xs sfields field_names field_labels in
  let newctx = Ctx.permute_raw newctx perm in
  let body_ty = apply_term emotive filter (CubeOf.singleton (field_tuple m values)) in
  let status, split =
    split_status_and_term window plus_lock ctm m No_boundary annotate comp id_perm (Some cmotive)
      status None in
  (* The type of the match comes from the motive, not the body, so if the body fails we can report its error as mortal and still synthesize, letting the enclosing term go on being checked. *)
  let body =
    Reporter.mortalize ~fallback:(fun () -> Term.Failed Potential) @@ fun () ->
    check status newctx body body_ty in
  check_highers highers;
  (split body, result_ty)

(* Compute the data for a split (see prepared_split), synthesizing its discriminee in the context locked by the given window modality, and failing if it doesn't belong to a record type.  Its pattern variables are ordinary variables even if it is higher-dimensional. *)
and prepare_split : type mode dom window a b c ac.
    (mode, a, b) Ctx.t ->
    (dom, window, mode) Modality.t ->
    a synth located ->
    (string option located * [ `Var | `Dot ]) list ->
    (a, c, ac) Raw.Patternvars.t located ->
    (mode, a, ac, b) prepared_split =
 fun ctx window tm labels xs ->
  let (Locked (plus_lock, lctx)) = Ctx.lock ctx window in
  let stm, varty = synth Kinetic lctx tm in
  let nonrecord () = fatal ?loc:tm.loc (Tuple_pattern_at_nonrecord (PVal (lctx, varty))) in
  match view_type varty "prepare_split" with
  | Canonical (_, Codata { eta = Eta; fields; env; _ }, ins, tyargs) -> (
      match is_id_ins ins with
      | None -> nonrecord ()
      | Some mn ->
          let m = cod_left_ins ins in
          (* The discriminee and its boundary. *)
          let faces =
            TubeOf.plus_cube tyargs
              (CubeOf.singleton { tm = eval_term (Ctx.env lctx) stm; ty = Lazy.from_val varty })
          in
          (* The fields of the record type.  As for a tuple, a modal field whose left adjoint is nonparametric disappears at the dimensions that it filters, so if it disappears at the dimension m of the split, it gets no variable.  But as for a tuple pattern in a let-binding (see bind_let_patterns), unlabeled components are still assigned to the fields by position including those that disappear, so a disappeared field can only be given as a dot ".".  We also record whether some earlier field disappears, since then an unlabeled component is displayed with its label (the display omits the disappeared field). *)
          let _, rfields =
            Bwd.fold_left
              (fun (filtered_before, acc)
                   (Entry
                      ( fld,
                        Codatafield (_, (Adjunction { left; _ } as adj), fld_plus_lock, Lower fldty)
                      ) :
                     (_ * _ * D.zero * _ * has_eta) Term.CodatafieldAbwd.entry) ->
                let (Has_filter mfilter) = Modality.filter left m in
                let field, filtered =
                  match Modality.filter_is_trivial m mfilter with
                  | Some _ -> (`Present (Split_field { fld; adj; fld_plus_lock; fldty }), false)
                  | None ->
                      ( `Filtered
                          (fun lbl loc ->
                            fatal ?loc (Extra_filtered_field_in_tuple (lbl, fld, left))),
                        true ) in
                ( filtered_before || filtered,
                  Bwd.Snoc (acc, (Field.to_string fld, field, filtered_before)) ))
              (false, Emp) fields in
          let rfields = Bwd.to_list rfields in
          let sfields =
            List.filter_map
              (function
                | _, `Present sfield, _ -> Some sfield
                | _, `Filtered _, _ -> None)
              rfields in
          let names =
            List.filter_map
              (function
                | name, `Present _, _ -> Some name
                | _, `Filtered _, _ -> None)
              rfields in
          (* The fields claimed by labeled components, which unlabeled components skip over. *)
          let labeled =
            List.filter_map (fun ((lbl : string option located), _) -> lbl.value) labels in
          (* Assign each component of the pattern to a field: a labeled one to the field with its label, and an unlabeled one to the first remaining field not claimed by a labeled component, whether or not it disappears.  We return a list, in the order given by the user, of the field names assigned to the variable components, with the labels to display them with. *)
          let rec assign labels remaining : (string * string option located) list =
            match labels with
            | [] ->
                (* If there are no more components in the pattern, any remaining fields in the record that exist at dimension m are errors. *)
                List.iter
                  (function
                    | name, `Present _, _ -> fatal ?loc:xs.loc (Missing_field_in_tuple_pattern name)
                    | _, `Filtered _, _ -> ())
                  remaining;
                []
            | ((lbl : string option located), kind) :: rest -> (
                let found, remaining' =
                  match lbl.value with
                  | Some name -> List_extra.extract (fun (fld, _, _) -> fld = name) remaining
                  | None ->
                      List_extra.extract (fun (fld, _, _) -> not (List.mem fld labeled)) remaining
                in
                match (found, kind) with
                | None, _ -> (
                    match lbl.value with
                    (* If there is a field with this label, it was already assigned to an earlier component. *)
                    | Some name when List.exists (fun (fld, _, _) -> fld = name) rfields ->
                        fatal ?loc:lbl.loc (Duplicate_field_in_tuple name)
                    | _ -> fatal ?loc:lbl.loc (Extra_field_in_tuple_pattern lbl.value))
                | Some (_, `Filtered _, _), `Dot -> assign rest remaining'
                | Some (name, `Present _, _), `Dot ->
                    fatal ?loc:lbl.loc (Dot_for_existing_field name)
                | Some (_, `Filtered err, _), `Var -> (
                    (* An unlabeled variable assigned by position to a disappeared field should have been a dot. *)
                    match lbl.value with
                    | Some _ -> err `Labeled lbl.loc
                    | None -> err `Unlabeled lbl.loc)
                | Some (name, `Present _, filtered_before), `Var ->
                    let display =
                      match lbl.value with
                      | None when not filtered_before -> lbl
                      | _ -> { lbl with value = Some name } in
                    (name, display) :: assign rest remaining') in
          let assigned = assign labels rfields in
          (* This is a list, in the textual order of variables supplied by the user pattern, of the position that their fields appear among the fields of the record type that exist at dimension m.  So for instance if the record type gives (fst, snd, thd) and the user said (thd, fst, snd) this is the list (2, 0, 1). *)
          let positions =
            List.map
              (fun (fld, _) ->
                let rec pos i = function
                  | [] -> fatal (Anomaly "unassigned field in tuple pattern")
                  | f :: fs -> if f = fld then i else pos (i + 1) fs in
                pos 0 names)
              assigned in
          (* Using this, we sort the user-supplied labels and variables into the order from the record type, and create the corresponding permutation on the raw indices. *)
          let in_field_order xs = List.map snd (List.sort compare (List.combine positions xs)) in
          let rec reorder_perm : type b bc d.
              (b, b) N.permute ->
              b N.t ->
              (b, d, bc) Raw.Patternvars.t ->
              int list ->
              int list ->
              (bc, bc) N.permute =
           fun p b xs positions placed ->
            match (xs, positions) with
            | [], [] -> p
            | Cube _ :: xs, pos :: positions ->
                let depth = List.length (List.filter (fun pos' -> pos' > pos) placed) in
                let i = N.index_of_int (N.suc b) depth <|> Anomaly "reorder_tuple_perm" in
                reorder_perm (N.insert p i) (N.suc b) xs positions (pos :: placed)
            | _ -> fatal (Anomaly "wrong number of pattern variables in tuple pattern") in
          Prepared_split
            {
              window;
              plus_lock;
              tm = stm;
              m;
              mn;
              faces;
              env;
              sfields;
              motive_dom = lazy (readback_val lctx varty);
              xs = xs.value;
              perm = reorder_perm N.Id (Ctx.raw_length ctx) xs.value positions [];
              field_names = in_field_order (patternvar_names xs.value);
              field_labels = in_field_order (List.map snd assigned);
            })
  | _ -> nonrecord ()

(* Extend a context by a new variable for each field of a record type, in order, with the given names, in a split.  As for a component of a tuple, the type of each variable is the type of the field with the tuple of the previous variables as the self, instantiated at the projections of the boundary of the discriminee, which also serves as the boundary of the self.  The variables for a modal field live behind a lock by the right adjoint of the field's adjunction, so they are annotated by the window modality composed with that right adjoint; and the self, which is annotated by the left adjoint there, is transported along the unit of the adjunction (see Norm.self_values). *)
and ext_field_vars : type mode dom window a c ac e m n mn ca.
    (mode, a, e) Ctx.t ->
    (dom, window, mode) Modality.t ->
    (dom, m, ca) env ->
    m D.t ->
    (m, n, mn) D.plus ->
    (mn, dom normal) CubeOf.t ->
    dom field_var Bwd.t ->
    (a, c, ac) Raw.Patternvars.t ->
    (dom, ca, n) split_field list ->
    string option list ->
    string option located list ->
    (mode, dom, ac, e) ext_field_vars =
 fun ctx window env m mn faces prev xs sfields names labels ->
  match (xs, sfields, names, labels) with
  | [], [], [], [] ->
      Ext_field_vars
        { ctx; values = Bwd.to_list prev; annotate = Zero (Eq (Ctx.mode ctx)); comp = Zero }
  | ( Cube _ :: xs,
      Split_field { fld; adj = Adjunction { right; _ } as adj; fld_plus_lock; fldty } :: sfields,
      x :: names,
      lbl :: labels ) ->
      let x = Option.value x ~default:(Field.to_string fld) in
      let (Comp wg) = Modality.comp right in
      let modality = Modality.comp_out window wg in
      let tyargs = TubeOf.boundary faces in
      let self = field_tuple m (Bwd.to_list prev) in
      let ty =
        tyof_lower_codatafield (self_values adj self tyargs) (self_tyargs adj tyargs) fld adj
          fld_plus_lock fldty env m mn ~key:`Nokey in
      let lvl = (Ctx.level ctx, 0) in
      let v = { tm = var modality lvl ty; ty = Lazy.from_val ty } in
      let newctx =
        Ctx.cube_vis ctx modality (Some x) (CubeOf.singleton (Ctx.Binding.make (Some lvl) v)) in
      let (Ext_field_vars { ctx; values; annotate; comp }) =
        ext_field_vars newctx window env m mn faces
          (Snoc (prev, Field_var (fld, adj, lbl.value, v.tm)))
          xs sfields names labels in
      Ext_field_vars
        {
          ctx;
          values;
          annotate =
            Suc
              ( Annotate { name = x; window; adj; field = fld; label = lbl.value; comp = wg },
                annotate );
          comp = Suc (Dim (D.zero, modality), comp);
        }
  | _ -> fatal (Anomaly "wrong number of pattern variables in tuple pattern")

(* Check the toggles of the ⤇ matches in a family generated by a deep match, of which this is the master. *)
and check_highers : bool ref located list -> unit =
 fun highers ->
  List.iter
    (fun b -> if not !(b.value) then mortal ?loc:b.loc (Zero_dimensional_cube_abstraction "match"))
    highers

and make_match_status : type dom window mode annotations a am b ab c n x y z s i r ra.
    (mode, a, potential) status ->
    (dom, window, mode) Modality.t ->
    (a, mode, window, dom, am) plus_lock ->
    (dom, am, kinetic) term ->
    n D.t ->
    (mode, a) Term.match_motive ->
    (mode, a, n) Term.branches Constr.Map.t ->
    (n, s, i, r) pbij ->
    (r, a, ra, mode) raising ->
    (s, mode, annotations, mode, mode, b, mode) MatchAnnotate.fwd_t ->
    (mode, b, mode, ra, unit, ab) Tctx.bcomp ->
    ((mode, x, z) Ctx.t * (mode, y, z) Ctx.t) option ->
    (c, ab) permute ->
    Constr.t ->
    (mode, c, potential) status =
 fun status window plus_lock newtm dim motive branches pbij raising annotate comp eval_readback perm
     constr ->
  rebase_status status eval_readback (fun tm ->
      let branches =
        add_branch constr pbij (Branch { raising; annotate; comp; perm; tm }) branches in
      Term.Match { window; plus_lock; tm = newtm; dim; motive; branches; display = None })

(* The status in which to check a branch of a match (or split), given the status of the whole match and a function inserting a body for the branch into the match being built.  If the branch refines the context, we transport the arguments of the current constant into the branch context by readback-eval. *)
and rebase_status : type mode a c x y z.
    (mode, a, potential) status ->
    ((mode, x, z) Ctx.t * (mode, y, z) Ctx.t) option ->
    ((mode, c, potential) term -> (mode, a, potential) term) ->
    (mode, c, potential) status =
 fun status eval_readback mk ->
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
           | Snoc (rest, Arg (filter, xs, ins)) ->
               let modality = Modality.filter_modality filter in
               let (Locked (plus, loldctx)) = Ctx.lock oldctx modality in
               let lnewenv = lock_env newenv plus in
               let erhead, errest = erapps oldctx newenv rest in
               ( erhead,
                 Snoc
                   ( errest,
                     Arg
                       ( filter,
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
  Potential (head, apps, fun tm -> hyp (mk tm))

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
        | Canonical (_, Data { dim; constrs = Snoc _ as constrs; _ }, _, _) ->
            go (err (`Missing (constructor_labels dim constrs))) tms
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
           ({ x = _; filter; doms; cods } : (dom, domodality, mode, dd, k) pi_args),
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
      let newctx = Ctx.vis ctx modality D.zero (D.zero_plus dim) names newnfs af in
      (* Locking newctx by the domain's own modality gives a context at the domain mode in which the just-bound variable(s) can be referred to without any explicit key, since the lock exactly matches their own annotating modality; we use this both to check emptiness of the discriminee below and to report errors about the domain type. *)
      let (Locked (plus_lock, wctx)) = Ctx.lock newctx modality in
      match (fa, first) with
      | Some (SFace_of fa), _ ->
          Lam
            ( xs,
              outer_dim,
              filter,
              Match
                {
                  window = modality;
                  plus_lock;
                  tm = Var (Index (Now, fa, modality, plus_with_locks_of_plus_lock plus_lock));
                  dim;
                  motive = `Nondep;
                  branches = Constr.Map.empty;
                  display = None;
                } )
      | None, `Notfirst ->
          Term.Lam (xs, outer_dim, filter, check_empty_match_lam newctx output `Notfirst)
      | None, `First ->
          Reporter.try_with
            (fun () ->
              Term.Lam (xs, outer_dim, filter, check_empty_match_lam newctx output `Notfirst))
            ~fatal:(fun d ->
              match d.message with
              | Invalid_refutation -> (
                  let firstty = firstty <|> Anomaly "missing firstty in checking []" in
                  match view_type firstty "is_empty" with
                  | Canonical (_, Data { dim; constrs; _ }, _, _) ->
                      missing_constructors (constructor_labels dim constrs)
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
and empty_witness : type mode a c.
    (mode, a, c) Ctx.t ->
    ?errors:Reporter.Code.t Bwd.t ->
    mode modal_binding_cube list ->
    ((mode, c, potential) term, Reporter.Code.t Bwd.t) Result.t =
 fun ctx ?(errors = Emp) -> function
  | [] -> Error errors
  | Modal (modality, nfs) :: nfss -> (
      match empty_witness_cube ctx modality nfs with
      | Error e -> empty_witness ctx ~errors:(Bwd.append errors e) nfss
      | Ok _ as r -> r)

and empty_witness_cube : type mode dom modality k a c.
    (mode, a, c) Ctx.t ->
    (dom, modality, mode) Modality.t ->
    (k, dom Binding.t) CubeOf.t ->
    ((mode, c, potential) term, Reporter.Code.t list) Result.t =
 fun ctx mu nfs ->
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
    (Constr.t, (mode, b, D.zero) Term.dataconstr) Abwd.t ->
    (Constr.label located * a Raw.dataconstr located) list ->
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
  | ( ({ value = c, suffix; loc = cloc }, { value = Dataconstr (args, output); loc }) :: raw_constrs,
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
      (* A duplicate constructor doesn't prevent us from going on with the first one of that name.  We still check the duplicate, to report any errors in it, but then we discard it. *)
      let duplicate = Abwd.mem c checked_constrs in
      if duplicate then mortal ?loc:cloc (Duplicate_constructor_in_data c);
      let add_constr (tm : (mode, b, kinetic) term) =
        if duplicate then checked_constrs
        else Abwd.add c (singleton_dataconstr D.zero Unraised tm) checked_constrs in
      let (Any intrinsic) =
        dim_of_string (String.concat "" suffix) <|> Anomaly "invalid dimension of constructor" in
      match (D.compare_zero intrinsic, output) with
      | Pos _, _ ->
          let recursive, constr =
            check_higher_dataconstr ~recursive status ctx c cloc intrinsic args output num_indices
          in
          let checked_constrs =
            if duplicate then checked_constrs else Abwd.add c constr checked_constrs in
          check_data ~recursive ~hints ~tyfam status ctx ty num_indices checked_constrs raw_constrs
      | Zero, Some output ->
          let crec, (checked_constrs : (Constr.t, (mode, b, D.zero) Term.dataconstr) Abwd.t) =
            Reporter.mortalize ~fallback:(fun () -> (`Recursive, add_constr (Term.Failed Kinetic)))
            @@ fun () ->
            (* If some of the argument types fail, we go on to check the others and the output type, and then the constructor fails. *)
            let Checked_tel (args, newctx), crec, _ =
              Positivity.scope @@ fun () -> check_tel ctx args in
            (* Note the type of each field is checked *kinetically*: it's not part of the case tree. *)
            let coutput = check Kinetic newctx output (universe (Ctx.mode ctx) D.zero) in
            if Telescope.has_failed args then fatal (Dependent "failed constructor argument");
            let err = Code.Invalid_constructor_type (c, Left "head must be current datatype") in
            match eval_term (Ctx.env newctx) coutput with
            | Neu
                { head = Live (Const { name = out_head; ins }); args = out_apps; value = _; ty = _ }
              -> (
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
                        | Eq -> (crec, add_constr (Telescope.pis args coutput))
                        | _ ->
                            (* This can happen if the number of indices expected, which is computed from the type the datatype is being checked against, differs from the number of arguments the current constant actually takes.  For instance, if a 'match' with an explicit motive is used to define an indexed family, the motive could specify fewer indices than the constant has. *)
                            fatal ?loc:output.loc
                              (Invalid_constructor_type (c, Left "wrong number of index arguments"))
                        ))
                | _ -> fatal ?loc:output.loc err)
            | _ -> fatal ?loc:output.loc err in
          check_data ~recursive:(Positivity.merge recursive crec) ~hints ~tyfam status ctx ty
            num_indices checked_constrs raw_constrs
      | Zero, None -> (
          (* If the output wasn't supplied, there can't be any indices. *)
          match num_indices with
          | Zero ->
              let crec, (checked_constrs : (Constr.t, (mode, b, D.zero) Term.dataconstr) Abwd.t) =
                Reporter.mortalize ~fallback:(fun () ->
                    (`Recursive, add_constr (Term.Failed Kinetic)))
                @@ fun () ->
                let Checked_tel (args, newctx), crec, _ =
                  Positivity.scope @@ fun () -> check_tel ctx args in
                if Telescope.has_failed args then fatal (Dependent "failed constructor argument");
                (* In this case, the output of the constructor is the datatype itself. *)
                let output =
                  readback_neu ~canonical:`Canonical newctx (head_of_potential head) current_apps
                in
                (crec, add_constr (Telescope.pis args output)) in
              check_data ~recursive:(Positivity.merge recursive crec) ~hints ~tyfam status ctx ty
                Fwn.zero checked_constrs raw_constrs
          | Suc _ ->
              mortal (Missing_constructor_type c);
              check_data ~recursive:`Recursive ~hints ~tyfam status ctx ty num_indices
                (add_constr (Term.Failed Kinetic))
                raw_constrs))

(* Check the type of a higher constructor of a datatype, whose intrinsic dimension i is positive.  This happens in the context of the datatype degenerated by i, so that each variable in that context, such as a parameter of the datatype, becomes a cube of variables.  The output type must be given explicitly, and must be the i-dimensional version of the datatype, applied to the degenerated versions of the parameters and to some indices, and fully instantiated.  Thus the constructor makes sense in any higher-dimensional version of the datatype, not only in one whose parameters are degenerate. *)
and check_higher_dataconstr : type mode a b c ac i j.
    recursive:Positivity.recursion ->
    (mode, b, potential) status ->
    (mode, a, b) Ctx.t ->
    Constr.t ->
    Asai.Range.t option ->
    i D.t ->
    (a, c, ac) Raw.tel ->
    ac check located option ->
    j Fwn.t ->
    Positivity.recursion * (mode, b, D.zero) Term.dataconstr =
 fun ~recursive status ctx c loc intrinsic args output num_indices ->
  let (Potential (head, current_apps, _)) = status in
  let (Degctx (plusmap, degctx, degenv)) = degctx ctx intrinsic in
  let constr tm = singleton_dataconstr intrinsic (Raised plusmap) tm in
  Reporter.mortalize ~fallback:(fun () -> (`Recursive, constr (Term.Failed Kinetic))) @@ fun () ->
  (* For now, we don't allow the HOTT direction. *)
  (match (Hott.occurs intrinsic, Endpoints.hott ()) with
  | true, Some _ -> fatal ?loc (Higher_constructor_in_hott_direction (c, intrinsic))
  | _ -> ());
  (match head with
  | Constant (_, _, n) -> (
      match D.compare_zero n with
      | Zero -> ()
      | Pos _ -> fatal (Unimplemented "higher constructors nested inside higher comatches"))
  | Meta _ -> ());
  let Checked_tel (args, newctx), crec, _ = Positivity.scope @@ fun () -> check_tel degctx args in
  let output = output <|> Missing_higher_constructor_type (c, intrinsic) in
  let coutput = check Kinetic newctx output (universe (Ctx.mode ctx) D.zero) in
  if Telescope.has_failed args then fatal (Dependent "failed constructor argument");
  with_loc output.loc @@ fun () ->
  let invalid why = Code.Invalid_constructor_type (c, Left why) in
  let dhead, dapps = degenerate_spine ctx degenv head current_apps in
  match (eval_term (Ctx.env newctx) coutput, dhead) with
  | ( Neu
        {
          head = Live (Const { name = out_head; ins });
          args = Snoc (out_apps, Inst (_, tube));
          value = _;
          ty = _;
        },
      Constant (cc, _, _) )
    when cc = out_head -> (
      match (is_id_ins ins, D.compare (TubeOf.out tube) intrinsic) with
      | None, _ -> fatal (invalid "no permutations are allowed")
      | _, Neq -> fatal (invalid "must be a version of the datatype of the constructor's dimension")
      | Some _, Eq -> (
          let (Split_apps (output_params, output_indices)) =
            split_apps_at_length dapps out_apps <|> invalid "wrong number of index arguments" in
          (* As in get_indices, the mode equation is available only at the end of the remaining applications. *)
          let rec count : type m1 m2. (m1, m2) Fwd_app.fwd -> (m1, m2) Eq.t * int = function
            | Nil -> (Eq, 0)
            | Cons (Arg (filter, _, ins), rest) -> (
                let Eq, n = count rest in
                match (is_id_ins ins, Modality.compare_id (Modality.filter_modality filter)) with
                | Some _, Eq -> (Eq, 1 + n)
                | None, _ -> fatal (invalid "no degeneracies are allowed")
                | _, Neq -> fatal (invalid "no modal applications are allowed"))
            | Cons (Field _, _) -> fatal (Anomaly "field is not an index") in
          let Eq, given_indices = count output_indices in
          (match equal_apps newctx dapps output_params with
          | None -> fatal (invalid "unequal parameters")
          | Some (Error why) -> fatal (Invalid_constructor_type (c, Right why))
          | Some (Ok ()) -> ());
          match given_indices = Fwn.to_int num_indices with
          | true -> (Positivity.merge recursive crec, constr (Telescope.pis args coutput))
          | false -> fatal (invalid "wrong number of index arguments")))
  | _ ->
      fatal
        (invalid "head must be a fully instantiated higher-dimensional version of current datatype")

(* The argument at position i of the constant that a type is an application of, for an ImplicitApp.  It must be an ordinary 0-dimensional non-modal argument at the ambient mode; if there is no such argument, the caller reports the goal as not having the shape it was looking for. *)
and implicit_goal_arg : type mode a b.
    (mode, a, b) Ctx.t -> (mode, kinetic) value -> int -> mode normal option =
 fun _ctx ty i ->
  (* A spine entry that can't be an implicit argument aborts the search: the mode equation the recursion returns isn't available at such an entry, so we can't just return "not found" from inside it. *)
  let exception No_arg in
  (* As in get_indices, the mode equation between the start of the remaining spine and the ambient mode only becomes available once we reach its end, so we return it from the recursion. *)
  let rec go : type m1. (m1, mode) Fwd_app.fwd -> int -> (m1, mode) Eq.t * m1 normal option =
   fun apps j ->
    match apps with
    | Nil -> (Eq, None)
    | Cons
        ( Arg
            (type dom modality n k m mk)
            ((filter, arg, ins) :
              (dom, modality, m1, n, m) Modality.filter_dim
              * (n, dom normal) CubeOf.t
              * (mk, m, k) insertion),
          rest ) -> (
        let Eq, found = go rest (j - 1) in
        if j <> 0 then (Eq, found)
        else
          let modality = Modality.filter_modality filter in
          match
            (is_id_ins ins, Modality.compare_id modality, D.compare (CubeOf.dim arg) D.zero)
          with
          | Some _, Eq, Eq -> (Eq, Some (CubeOf.find_top arg))
          | _ -> raise No_arg)
    | Cons (Field _, _) -> raise No_arg in
  match ty with
  | Neu { head = Live (Const _); args; value = _; ty = _ } -> (
      match args with
      | Snoc (_, Inst _) -> None
      | Emp | Snoc (_, Arg _) | Snoc (_, Field _) -> (
          try
            match go (Fwd_app.of_apps args) i with
            | Eq, nf -> nf
          with No_arg -> None))
  | _ -> None

(* Get the indices from the codomain of a constructor's type. *)
and get_indices : type mode hmode1 hmode2 a b any1 any2.
    (mode, a, b) Ctx.t ->
    Constr.t ->
    (hmode1, mode, any1, live, kinetic) apps ->
    (hmode2, mode, any2, live, kinetic) apps ->
    Asai.Range.t option ->
    (mode, b, kinetic) term Vec.wrapped =
 fun ctx c current output loc ->
  with_loc loc @@ fun () ->
  (* A higher-dimensional version of the datatype, such as an identity type of it, has the correct head but is instantiated.  We have to exclude this first, since an instantiation can't be part of the parameters or indices. *)
  (match output with
  | Snoc (_, Inst _) ->
      fatal (Invalid_constructor_type (c, Left "datatype must be zero-dimensional"))
  | _ -> ());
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
            ((filter, arg, ins) :
              (dom, modality, m1, n, m) Modality.filter_dim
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
  | Some (Error why) -> fatal (Invalid_constructor_type (c, Right why))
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
        Neu { head; args; value = ready value; ty = lazy (inst (universe mode dim) tyargs) } in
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
    (Field.wrapped located * a Raw.codatafield) list ->
    (mode, b, potential) term =
 fun status ctx opacity eta hints tyargs checked_fields fibrancy raw_fields ->
  let dim = TubeOf.inst tyargs in
  match raw_fields with
  | [] ->
      with_codata_so_far status eta ctx opacity hints dim tyargs checked_fields fibrancy
      @@ fun _ codataterm -> codataterm
  | ({ value = Wrap fld; loc }, Codatafield (x, lock, self_ty, rty)) :: raw_fields -> (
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
          | ( Neu { head = Live (Const { name; ins = _ }); args; value = _; ty = _ },
              Potential (Constant (pname, _, _), pargs, _) ) ->
              if name = pname then
                match equal_apps ctx args pargs with
                | None -> fatal (Invalid_self_variable_type (fld, Left "unequal parameters"))
                | Some (Error why) -> fatal (Invalid_self_variable_type (fld, Right why))
                | Some (Ok ()) -> ()
              else fatal err
          | _ -> fatal err)
      | None -> ());
      (* Two fields can't share a name, even if one is lower and one is higher or they are higher in different directions, since projections at that name would be ambiguous.  If they do, we report it, and then still check the type of the later field, to report any errors in it, but discard it, since there is already a field by that name. *)
      let duplicate =
        match CodatafieldAbwd.find_string_opt checked_fields (Field.to_string fld) with
        | None -> false
        | Some (CodatafieldAbwd.Entry (fld', _)) ->
            (match (D.compare_zero (Field.dim fld), D.compare_zero (Field.dim fld')) with
            | Zero, Pos _ | Pos _, Zero ->
                mortal ?loc (Lower_and_higher_methods_in_codata (Field.to_string fld))
            | Zero, Zero | Pos _, Pos _ -> mortal ?loc (duplicate_field_in_type eta fld));
            true in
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
          let add_field entry =
            if duplicate then (checked_fields, fibrancy)
            else
              ( Bwd.Snoc (checked_fields, entry),
                Fibrancy.Codata.add_field (Ctx.mode ctx) fibrancy entry ) in
          (* If the field fails to typecheck, we record its type as Failed. *)
          let failed : type f g gmode ag.
              (mode, f, g, gmode) Modalcell.adjunction ->
              (b, mode, g, gmode, ag) plus_lock ->
              (mode * b * D.zero * n * et) Term.CodatafieldAbwd.t
              * (mode, n, n, b, et) Fibrancy.Codata.t =
           fun adj plus_lock ->
            add_field (Entry (fld, Codatafield (x, adj, plus_lock, Lower (Term.Failed Kinetic))))
          in
          let checked_fields, fibrancy =
            match
              Reporter.mortalize ~fallback:(fun () -> None) (fun () -> Some (get_adjunction ()))
            with
            (* If we couldn't even find the adjunction of the field, we use the identity one to make it as failed. *)
            | None -> failed (Modalcell.id_adjunction (Ctx.mode ctx)) (plus_no_lock (Ctx.mode ctx))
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
                      (Unimplemented "nonparametric modal fields of higher-dimensional codatatypes")
                | Some Eq ->
                    let newctx = Ctx.cube_vis lctx left x (self adj) in
                    (* Note the type of each field is checked *kinetically*: it's not part of the case tree. *)
                    let cty = check Kinetic newctx rty (universe (Modality.src right) D.zero) in
                    add_field (Entry (fld, Codatafield (x, adj, plus_lock, Lower cty)))) in
          check_codata status ctx opacity eta hints tyargs checked_fields fibrancy raw_fields
      | Pos _, Zero, Noeta ->
          (* Higher-dimensional field, currently requires a zero-dimensional codatatype (non-Gel). *)
          let add_field entry =
            if duplicate then checked_fields else Bwd.Snoc (checked_fields, entry) in
          (* If the field fails to typecheck, we record its type as Failed. *)
          let failed : type f g gmode.
              (mode, f, g, gmode) Modalcell.adjunction ->
              (mode * b * D.zero * n * et) Term.CodatafieldAbwd.t =
           fun adj ->
            let (Adjunction { left; right; _ }) = adj in
            let (Locked (plus_lock, lctx)) = Ctx.lock ctx right in
            let newctx = Ctx.cube_vis lctx left x (self adj) in
            let (Degctx (plusmap, _, _)) = degctx newctx (Field.dim fld) in
            let fldty = singleton_fieldtype (Field.dim fld) plusmap (Term.Failed Kinetic) in
            add_field
              (Entry (fld, Codatafield (x, adj, plus_lock, Higher (readback_ctx lctx, fldty))))
          in
          let checked_fields =
            match
              Reporter.mortalize ~fallback:(fun () -> None) (fun () -> Some (get_adjunction ()))
            with
            (* If we couldn't even find the adjunction of the field, we use the identity one to mark it as failed. *)
            | None -> failed (Modalcell.id_adjunction (Ctx.mode ctx))
            | Some (Any_adjunction adj) -> (
                Reporter.mortalize ~fallback:(fun () -> failed adj) @@ fun () ->
                let (Adjunction { left; right; _ }) = adj in
                let i = Field.dim fld in
                (* A higher field can't involve the direction of higher observational type theory once its fibrancy is active, since there is no consistent way to compute the fibrancy of such a codatatype (issue #258).  While bootstrapping, the fibrancy is not active, and the definition of fibrancy itself is a codatatype with such fields. *)
                (match (Hott.occurs i, Endpoints.hott ()) with
                | true, Some _ -> fatal ?loc (Higher_field_in_hott_direction fld)
                | _ -> ());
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
                    let newctx = Ctx.cube_vis lctx left x (self adj) in
                    let fldtermctx = readback_ctx lctx in
                    (* Only then do we degenerate the whole thing by the field's intrinsic dimension, which makes the self variable into an i-dimensional cube along with the rest of the context. *)
                    let (Degctx (plusmap, degctx, _)) = degctx newctx i in
                    let cty = check Kinetic degctx rty (universe (Modality.src right) D.zero) in
                    (* Since the codatatype has evaluation dimension zero, that declared type is the field's only instance. *)
                    add_field
                      (Entry
                         ( fld,
                           Codatafield
                             ( x,
                               adj,
                               plus_lock,
                               Higher (fldtermctx, singleton_fieldtype i plusmap cty) ) ))) in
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
  | Ext ({ value = None; _ }, _, _, _) | Same ({ value = None; _ }, _) ->
      fatal (Anomaly "unnamed field in check_record")
  | Ext ({ value = Some name; loc }, modality, rty, raw_fields) ->
      check_record_field status dim ctx opacity hints tyargs vars ctx_fields fplus af checked_fields
        fibrancy (locate_opt loc name)
        (fun newctx ->
          match Modality.of_name_tgt (Ctx.mode ctx) modality.value with
          | Error e -> modality_fatal "field annotation" (e :> modality_error)
          | Ok (Wrap modality) -> (
              match Modality.compare_id modality with
              | Neq -> fatal (Unimplemented "modal record fields in telescope syntax")
              | Eq -> check Kinetic newctx rty (universe (Ctx.mode ctx) D.zero)))
        raw_fields
  (* A field sharing the type of the previous one, such as snd in "sig (fst snd : A)".  The field variables are projections of the self variable, so all the fields are checked in the same context, and we can reuse the checked type of the previous field.  If that failed to typecheck, it is Failed, its error has already been reported, and this field is Failed too. *)
  | Same ({ value = Some name; loc }, raw_fields) ->
      check_record_field status dim ctx opacity hints tyargs vars ctx_fields fplus af checked_fields
        fibrancy (locate_opt loc name)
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
    string located ->
    ((mode, af, (b, (mode id, n) dim_entry) snoc) Ctx.t ->
    (mode, (b, (mode id, n) dim_entry) snoc, kinetic) term) ->
    (af N.suc, d, acd) Raw.tel ->
    (mode, b, potential) term =
 fun status dim ctx opacity hints tyargs vars ctx_fields fplus af checked_fields fibrancy
     { value = name; loc } field_ty raw_fields ->
  with_codata_so_far status Eta ctx opacity hints dim tyargs checked_fields fibrancy
  @@ fun (Self_vars { self }) _ ->
  let fld = Field.intern name D.zero in
  (* If there is already a field by this name, we report it, and then still check the type of this one, to report any errors in it, but omit it from the record type.  We do have to include a field variable for it in the context of the later fields, since those are scoped over it; but that variable is a projection at the same name, so it refers to the first field. *)
  let duplicate = Option.is_some (CodatafieldAbwd.find_string_opt checked_fields name) in
  if duplicate then mortal ?loc (Duplicate_field_in_record fld);
  let add_field cty =
    if duplicate then (cty, checked_fields, fibrancy)
    else
      let entry =
        CodatafieldAbwd.Entry
          ( fld,
            Codatafield
              (None, Modalcell.id_adjunction (Ctx.mode ctx), plus_no_lock (Ctx.mode ctx), Lower cty)
          ) in
      ( cty,
        Bwd.Snoc (checked_fields, entry),
        Fibrancy.Codata.add_field (Ctx.mode ctx) fibrancy entry ) in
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
    ((string * string list) option located * [ `Normal | `Cube ] located * a check option located)
    Bwd.t ->
    (mode, b, s) term =
 fun status eta ctx ty m mn ({ fields; _ } as codata_args) tyargs tms ->
  (* If there is more than one component with the same label, we report the later ones, and attach them to the first one so that they can be checked at the same type, to report any errors in them, but then discarded. *)
  let tms =
    Bwd.fold_left
      (fun tms ((lbl : _ located), cube, ({ value; loc } as tm : a check option located)) ->
        match lbl.value with
        | Some fld when Abwd.mem lbl.value tms ->
            mortal ?loc:lbl.loc (duplicate_field_in_struct eta fld);
            let add_duplicate (cube, (first : a struct_component located)) =
              match first.value with
              | `Given (x, dups) -> (cube, { first with value = `Given (x, Bwd.Snoc (dups, tm)) })
              | `Taken -> (cube, first) in
            Abwd.update lbl.value (Option.map add_duplicate) tms
        | _ -> Abwd.add lbl.value (cube, locate_opt loc (`Given (value, Bwd.Emp))) tms)
      Abwd.empty tms in
  (* If a field fails to typecheck, it is recorded as Failed, so that we can go on to check later fields: those that depend on the failed one will then fail dependently. *)
  (* The type of each record field, at which we check the corresponding field supplied in the struct, is the type associated to that field name in general, evaluated at the supplied parameters and at "the term itself".  We don't have the whole term available while typechecking, of course, but we can build a version of it that contains all the previously typechecked fields, which is all we need for a well-typed record.  So we iterate through the fields (in the order specified in the *type*, since that determines the dependencies) while also accumulating the previously typechecked and evaluated fields.  At the end, we throw away the evaluated fields (although as usual, that seems wasteful).  Note that check_fields returns a modified version of the *user* fields 'tms', since it may need to resolve positional fields to named ones. *)
  let tms, ctms =
    check_fields status eta ctx ty m mn codata_args
      (* We convert the backwards alist of fields and types into a forwards list, for forwards recursion.  This should contain each field name only once, even for higher fields, since it comes from the codatatype where all the instances of a higher field are grouped into a pbijmap. *)
      (Bwd.to_list fields)
      tyargs tms Emp Emp in
  (* We had to typecheck the fields in the order given in the record type, since later ones might depend on earlier ones.  But then we re-order them back to the order given in the struct, to match what the user wrote. *)
  let fields =
    Bwd.fold_left
      (fun fields -> function
        (* If the term is still there, or if there are any remaining unlabeled fields, they are extra. *)
        | Some fldins, (_, { value = `Given _; loc = tmloc }) ->
            mortal ?loc:tmloc (extra_field_in_struct eta fldins);
            fields
        | None, (_, tm) ->
            mortal ?loc:tm.loc (Extra_field_in_tuple None);
            fields
        | Some (fld, _), (_, { value = `Taken; loc = tmloc }) -> (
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
    ((string * string list) option, [ `Normal | `Cube ] located * a struct_component located) Abwd.t ->
    (* The fields we have checked so far *)
    (mode * (m * b * s * et)) Term.StructfieldAbwd.t ->
    (* Evaluated versions of the fields we have checked so far *)
    (mode * m * s * et) Value.StructfieldAbwd.t ->
    ((string * string list) option, [ `Normal | `Cube ] located * a struct_component located) Abwd.t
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
      let prev_etm = Neu { head; args; value = ready (Val str); ty = Lazy.from_val ty } in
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
    ((string * string list) option, [ `Normal | `Cube ] located * a struct_component located) Abwd.t ->
    (mode * (m * b * s * et)) Term.StructfieldAbwd.t ->
    (mode * m * s * et) Value.StructfieldAbwd.t ->
    ((string * string list) option, [ `Normal | `Cube ] located * a struct_component located) Abwd.t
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
            (* We remove an explicit occurrence from the user's fields, so that it isn't also reported as an extra field.  It must be a dot. *)
            match Abwd.extract key tms with
            | tms, Some (_, { value = `Given (None, _); _ }) -> tms
            | tms, Some (_, { value = `Given (Some _, _); loc }) ->
                mortal ?loc (Extra_filtered_field_in_tuple (`Labeled, fld, left));
                tms
            | _, Some (_, { value = `Taken; _ }) -> fatal (Anomaly "accessing same field twice")
            | _, None -> (
                (* Otherwise, the next unlabeled component, if any, is assigned to this field by position, so it must be a dot, which we remove.  If it isn't, we report that, but leave it for the following fields, as it was probably intended for one of them. *)
                match Abwd.extract_first None tms with
                | rest, Some (_, { value = `Given (None, _); _ }) -> rest
                | _, Some (_, { value = `Given (Some _, _); loc }) ->
                    mortal ?loc (Extra_filtered_field_in_tuple (`Unlabeled, fld, left));
                    tms
                | _, Some (_, { value = `Taken; _ }) ->
                    fatal (Anomaly "taken unlabeled field still unlabeled")
                | _, None -> tms) in
          check_fields status eta ctx ty m mn codata_args fields tyargs tms ctms etms
      | Some Eq -> (
          match (fldty, status, eta) with
          | Lower fldty, _, _ ->
              let ins = ins_zero m in
              (* Whether some field before this one in the record type is modally filtered away at dimension m. *)
              let filtered_before =
                let rec go = function
                  | [] -> false
                  | Term.CodatafieldAbwd.Entry (f, Codatafield (_, Adjunction { left; _ }, _, _))
                    :: rest ->
                      Field.to_string f <> Field.to_string fld
                      &&
                      let (Has_filter filter) = Modality.filter left m in
                      Option.is_none (Modality.filter_is_trivial m filter) || go rest in
                go (Bwd.to_list codata_args.fields) in
              (* The component of a modal field is checked in the context locked by the right adjoint of the field's adjunction (which is trivial for ordinary fields). *)
              let (Locked
                     (type bl)
                     ((ctx_plus_lock, lctx) :
                       (b, mode, g, gmode, bl) plus_lock * (gmode, a, bl) Ctx.t)) =
                Ctx.lock ctx right in
              let mkstatus lbl : (mode, b, s) status -> (gmode, bl, s) status = function
                | Kinetic -> Kinetic
                | Potential (c, args, hyp) ->
                    let c, args = key_potential adj c args in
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
              let field, dups, tms =
                match
                  Abwd.find_opt_and_update key key
                    (fun (cube, x) -> (cube, locate_opt x.loc `Taken))
                    tms
                with
                | Some ((cube, { value = `Given (Some tm, dups); loc }), tms) ->
                    (match (cube.value, D.compare_zero m) with
                    | `Cube, Zero ->
                        mortal ?loc:cube.loc (Zero_dimensional_cube_abstraction "comatch")
                    | _ -> ());
                    (Some ({ value = tm; loc }, `Labeled), dups, tms)
                | Some ((_, { value = `Given (None, dups); loc }), tms) ->
                    mortal ?loc (Dot_for_existing_field (Field.to_string fld));
                    (None, dups, tms)
                | Some ((_, { value = `Taken; _ }), _) ->
                    fatal (Anomaly "accessing same field twice")
                | None -> (
                    match
                      Abwd.find_opt_and_update None key
                        (fun (cube, x) -> (cube, locate_opt x.loc `Taken))
                        tms
                    with
                    | Some ((cube, { value = `Given (Some tm, dups); loc }), tms) ->
                        (match (cube.value, D.compare_zero m) with
                        | `Cube, Zero ->
                            mortal ?loc:cube.loc (Zero_dimensional_cube_abstraction "comatch")
                        | _ -> ());
                        (* If an earlier field is filtered away, the display omits it, so this component couldn't be assigned to its field by position there: we record it as labeled. *)
                        let lbl = if filtered_before then `Labeled else `Unlabeled in
                        (Some ({ value = tm; loc }, lbl), dups, tms)
                    | Some ((_, { value = `Given (None, dups); loc }), tms) ->
                        mortal ?loc (Dot_for_existing_field (Field.to_string fld));
                        (None, dups, tms)
                    | Some ((_, { value = `Taken; _ }), _) ->
                        fatal (Anomaly "accessing same field twice")
                    | None ->
                        (* A missing field is recorded as Failed, like one that fails to typecheck. *)
                        mortal (missing_field_in_struct eta fld);
                        (None, Emp, tms)) in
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
              (* Note that if any previous fields have failed, then they are Failed in prev_etm, and so if the type of this field needs to inspect the value of any of them, it fails silently. *)
              let check_component tm lbl =
                (* We don't need the error-checking of tyof_field, since we are getting our fields directly from the codatatype definition and so we already know that they have the right dimensions.  So we can call directly into the helper function tyof_lower_codatafield.  Note that we pass it prev_etm, env, and tyargs that consist of values in the old context, but the return value ety is in the new degenerated context. *)
                let ety =
                  tyof_lower_codatafield (self_values adj prev_etm tyargs) (self_tyargs adj tyargs)
                    fld adj fld_plus_lock fldty env m mn ~key:`Nokey in
                check (mkstatus lbl status) lctx tm ety in
              let etms, ctms =
                match field with
                | None -> add_field (Term.Failed (energy status)) `Labeled
                | Some (tm, lbl) ->
                    Reporter.mortalize ~fallback:(fun () ->
                        add_field (Term.Failed (energy status)) lbl)
                    @@ fun () -> add_field (check_component tm lbl) lbl in
              check_duplicates dups (fun tm -> ignore (check_component tm `Labeled));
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
    ((string * string list) option, [ `Normal | `Cube ] located * a struct_component located) Abwd.t ->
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
    ((string * string list) option, [ `Normal | `Cube ] located * a struct_component located) Abwd.t
    * (mode * (m * b * potential * no_eta)) Term.StructfieldAbwd.t =
 fun status ctx ty m intrinsic ({ env; _ } as codata_args) fields tyargs tms ctms etms fld adj
     ctx_plus_lock cvals evals pbijs prev_etm fld_plus_lock fldtermctx ic0 fldty ->
  let (Adjunction { left; right; _ }) = adj in
  (* We recurse through all the partial bijections that could be associated to this field name. *)
  match Seq.uncons pbijs with
  | Some
      ( Pbij_between
          (type s r)
          (Pbij (type h) ((fldins, fldshuf) : (m, s, h) insertion * (r, h, i) shuffle) as pbij :
            (m, s, i, r) pbij),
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
            let head, args = degenerate_spine ctx degenv head args in
            let head, args = key_potential adj head args in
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
      let tm, dups, tms =
        match
          Abwd.find_opt_and_update key key (fun (cube, x) -> (cube, locate_opt x.loc `Taken)) tms
        with
        | Some ((cube, { value = `Given (Some tm, dups); loc }), tms) ->
            (match (cube.value, D.compare_zero m) with
            | `Cube, Zero -> mortal ?loc:cube.loc (Zero_dimensional_cube_abstraction "comatch")
            | _ -> ());
            (Some { value = tm; loc }, dups, tms)
        | Some ((_, { value = `Given (None, dups); loc }), tms) ->
            mortal ?loc
              (Dot_for_existing_field
                 (Field.strings_to_string (Field.to_string fld) (strings_of_pbij pbij)));
            (None, dups, tms)
        | Some ((_, { value = `Taken; _ }), _) -> fatal (Anomaly "accessing same method twice")
        (* Higher fields cannot be positional *)
        | None ->
            (* A missing method is recorded as Failed, like one that fails to typecheck. *)
            mortal (Missing_method_in_comatch (fld, Some pbij));
            (None, Emp, tms) in
      let check_component (tm : a check located) =
        (* Go into the location of the field right away, so that errors in dimension calculations will be labeled by the right field. *)
        with_loc tm.loc @@ fun () ->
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
            (CubeOf.mmap { map = (fun _ [ v ] -> act_value v (id_deg D.zero) unit) } [ vs ]) in
        (* Evaluate the type for this instance of the field (behind the lock by the right adjoint, hence with no counit keying), and check the user's term against it in the locked degenerated context. *)
        let ety =
          tyof_higher_codatafield values dtyargs r_m fld adj env fldins ~shuf fld_plus_lock
            fldtermctx ic0 fldty ~key:`Nokey in
        check newstatus lctx tm ety in
      let evals, cvals =
        match tm with
        | None -> add_val (Term.Failed Potential)
        | Some tm ->
            (* We trap any errors produced by 'tyof_field' or 'check', adding them instead to the list of accumulated errors, recording this method as Failed, and going on.  Note that if any previous fields have failed, then they are Failed in prev_etm, and so if the type of this field needs to inspect the value of any of them, it fails silently. *)
            Reporter.mortalize ~fallback:(fun () -> add_val (Term.Failed Potential)) @@ fun () ->
            add_val (check_component tm) in
      check_duplicates dups (fun tm -> ignore (check_component tm));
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
        | Found (Lookup { result; value; dirt; modality; insert; plus = plus_tgt }) -> (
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
                  ( Term.Var (Index (insert, fa, modality, plus_with_locks_of_plus_lock plus_src)),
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
                                (insert, id_sface n, modality, plus_with_locks_of_plus_lock plus_src))),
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
        let (Definition { mode; ty; _ }) = Global.find_const name in
        match Modal.Mode.compare mode (Ctx.mode ctx) with
        | Eq -> (realize status (Const name), eval_term (Emp (mode, D.zero)) ty)
        | Neq -> fatal (Mode_mismatch (`User, "synthesizing constant", mode, None, Ctx.mode ctx)))
    | Field (tm, fld, lock), _ -> (
        (* To take a field of something, the type of the something must be a record-type that contains such a field, possibly substituted to a higher dimension and instantiated.  For a modal field the term is synthesized in a context locked by the left adjoint of the field's adjunction, which the user must specify (since we don't yet know the field's adjunction, different types could reuse the field name).  An unannotated projection uses the identity modality. *)
        (* tyof_field_withname verifies that fm is the left adjoint of the field's adjunction, so the resulting type is keyed by the counit into the ambient context. *)
        let synth_field : type dom f. (dom, f, mode) Modality.t -> _ =
         fun fm ->
          let (Locked (plus_lock, lctx)) = Ctx.lock ctx fm in
          let stm, sty = synth Kinetic lctx tm in
          let etm = eval_term (Ctx.env lctx) stm in
          let WithIns (fld, ins), newty = tyof_field_withname fm lctx etm sty fld in
          (realize status (Field (Kinetic, Modal (fm, plus_lock, stm), fld, ins)), newty) in
        match lock with
        | None -> (
            (* If the head is a variable or a constant, we can infer the locking modality from its type. *)
            match infer_field_lock ctx tm.value fld with
            | Some (Wrap fm) -> synth_field fm
            | None -> synth_field (Modality.id (Ctx.mode ctx)))
        | Some lockname -> (
            match Modality.of_name_tgt (Ctx.mode ctx) lockname.value with
            | Error e -> modality_fatal "field projection locking annotation" (e :> modality_error)
            | Ok (Wrap fm) -> synth_field fm))
    | Key (tm, keyname), _ ->
        let (Key_in_ctx (cell, Found_plus_with_locks plus_tgt)) =
          key_in_ctx "checking key" ctx keyname in
        let (Replaced (newctx, plus_src)) =
          Ctx.replace_locks ctx (Hidden_variable `Key) plus_tgt (Modalcell.vsrc cell) in
        let tm, sty = synth Kinetic newctx tm in
        (realize status (Key { tm; cell; plus_tgt; plus_src }), act_value sty (deg_zero D.zero) cell)
    | UU umode, _ -> (
        match Modal.Mode.compare umode mode with
        | Eq -> (realize status (Term.UU (mode, D.zero)), universe mode D.zero)
        | Neq -> fatal (Mode_mismatch (`User, "synthesizing universe", umode, None, mode)))
    | Pi (xs, modality, dom, cod), _ -> (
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
                  let plus_tgt = plus_with_locks_of_dim_plus_lock D.zero modality newplus in
                  let newcdom = weaken_gen plus_src cdom plus_tgt in
                  pi
                    (singleton_variables D.zero (View.hinted x.value edom))
                    (Modal (modality, plus_src, cdom))
                    (bind newctx newplus newcdom xs cod) in
            (realize status (bind ctx plus cdom xs cod), universe mode D.zero))
    | HigherPi (xs, modality, dom, cod), _ -> (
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
                          let newctx = Ctx.cube_vis ctx modality x binds in
                          let (Locked (newplus, _)) = Ctx.lock newctx modality in
                          let plus_tgt = plus_with_locks_of_dim_plus_lock k modality newplus in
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
                                            Ctx.cube_vis ctx modality x (CubeOf.subcube fb binds)
                                          in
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
                                        doms = Modal (modality, plus, cdoms);
                                        cods = ccods;
                                      },
                                    inst (universe mode n) tyargs ))
                          | _ -> fatal (Invalid_higher_function "invalid single codomain")) in
                    let tm, ty = bind ctx plus cdoms xs cod in
                    (realize status tm, ty))
            | _ -> fatal (Invalid_higher_function "invalid single domain")))
    | ( InstHigherPi
          (type n nb an c anc)
          ((n', doms, extras, cod) :
            n D.pos * (a, nb, an) Raw.tel * (an, c, anc) Raw.Namevec.t * anc check located),
        _ ) -> (
        let modalities = Raw.mods_of_tel doms in
        let modality =
          List.fold_left
            (fun (m1 : mode Modality.src_wrapped option) m2 ->
              match (m1, Modality.of_name_tgt mode m2.value) with
              | _, Error e -> modality_fatal "synthesizing higher pi-type" (e :> modality_error)
              | None, Ok m -> Some m
              | Some (Wrap m1), Ok (Wrap m2) -> (
                  match Modality.compare m1 m2 with
                  | Eq -> Some (Wrap m1)
                  | Neq -> fatal (Modality_mismatch (`User, "synthesizing higher pi-type", m1, m2))))
            None modalities in
        match modality with
        | None -> fatal (Anomaly "no modality found when synthesizing higher pi-type")
        | Some (Wrap (type dom modality) (modality : (dom, modality, mode) Modality.t)) ->
            (* The dimension annotating the arrow is the outer (unfiltered) dimension n.  We filter it by the modality to obtain the dimension k of the cube of domains. *)
            let n = D.pos n' in
            let (Has_filter (type kf) (nfilter : (dom, modality, mode, kf, n) Modality.filter_dim))
                =
              Modality.filter modality n in
            let k = Modality.filtered n nfilter in
            (* We check one group of domains, ending with a primary domain, which may be shared by some further variables (extras), each of which forms another group with only that domain.  The previous evaluated domain is supplied when the group starts with a domain that shares it. *)
            let rec group : type a b r ar c arc.
                (mode, a, b) Ctx.t ->
                (a, r, ar) Raw.tel ->
                ((dom, kinetic) value * Asai.Range.t option) option ->
                (ar, c, arc) Raw.Namevec.t ->
                arc check located ->
                (mode, b, kinetic) term =
             fun ctx doms prev extras cod ->
              let (Locked (plus, lctx)) = Ctx.lock ctx modality in
              let domstbl = Hashtbl.create 10 in
              let varstbl = Hashtbl.create 10 in
              (* We check the domains by traversing the faces of the filtered dimension k, consuming entries of the raw telescope as we go and raising an error if there are too few.  The state of the traversal carries the current context along with a witness of its raw length and the remaining telescope, which keeps the raw indices of the telescope entries aligned with the context. *)
              let module S = struct
                (* The state also remembers the evaluated type of the previous domain and its location, in case the next one shares it. *)
                type _ t =
                  | State : {
                      xctx : (dom, 'ac, 'e) Ctx.t;
                      plus : (a, 'c, 'ac) N.plus;
                      tele : ('ac, 'r, ar) Raw.tel;
                      prev : ((dom, kinetic) value * Asai.Range.t option) option;
                    }
                      -> 'c t

                (* The next domain: its variable, its evaluated type and location, and the rest of the telescope. *)
                type _ entry =
                  | Entry :
                      string option located
                      * (dom, kinetic) value
                      * Asai.Range.t option
                      * ('ac N.suc, 'r, ar) Raw.tel
                      -> 'ac entry
              end in
              let module Build = NICubeOf.Traverse (S) in
              let build : type left m.
                  (m, kf) sface -> left S.t -> (left, m, binder_name) Build.fwrap_left =
               fun s (State { xctx; plus = ac; tele; prev }) ->
                let (Entry (x, edom, domloc, rest)) : _ S.entry =
                  match tele with
                  | Emp -> fatal (Not_enough_domains k)
                  | Ext (x, _, dom, rest) ->
                      (* We check the domains against universe 0, since they should be fully instantiated. *)
                      let cdom = check Kinetic xctx dom (universe (Modality.src modality) D.zero) in
                      Entry (x, eval_term (Ctx.env xctx) cdom, dom.loc, rest)
                  (* A domain that shares the type of the previous one, which was checked in the scope outside both of them, has the same evaluated type. *)
                  | Same (x, rest) -> (
                      match prev with
                      | Some (edom, domloc) -> Entry (x, edom, domloc, rest)
                      | None -> fatal (Anomaly "Same at the start of a telescope")) in
                let m = dom_sface s in
                (* Further errors here should also be reported on the relevant domain term. *)
                with_loc domloc @@ fun () : (left, m, binder_name) Build.fwrap_left ->
                (* No_such_level indicates a readback failure, meaning that some domain or boundary was not defined in the correct context (e.g. used unavailable variables). *)
                Reporter.try_with ~fatal:(fun d ->
                    match d.message with
                    | No_such_level _ ->
                        fatal ?loc:d.explanation.loc
                          (Invalid_higher_function "invalid domain scope")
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
                          equal_nf xctx arg
                            (Hashtbl.find varstbl (SFace_of (comp_sface s (sface_of_tface t))))
                        with
                        | Ok () -> ()
                        | Error _ -> fatal (Invalid_higher_function "invalid domain boundary"));
                  }
                  [ tyargs ];
                (* We "return" the domain term by adding it to a hashtbl. *)
                Hashtbl.add domstbl (SFace_of s) dom;
                (* I think we want the identity modalities here since this is temporary for adding a bunch of domains to the same context. *)
                let idm = Modality.id (Ctx.mode xctx) in
                let newctx = Ctx.ext xctx idm x.value edom in
                (* We also get and store the normal corresponding to this variable, for checking the tyargs of later domains. *)
                (match Ctx.lookup newctx (Top, None) with
                | Found (Lookup { value; modality; plus = Plus_with_locks (_, locks); _ }) -> (
                    (* The modality and lock must be trivial since we just added it. *)
                    match (Modality.compare_id modality, Modality.compare_id (Locks.cod locks)) with
                    | Eq, Eq -> Hashtbl.add varstbl (SFace_of s) value
                    | _ -> fatal (Anomaly "invalid modalities when checking InstHigherPi"))
                | Aliased _ -> fatal (Anomaly "alias when checking InstHigherPi"));
                Fwrap
                  ( NFamOf (View.hinted x.value edom),
                    State { xctx = newctx; plus = Suc ac; tele = rest; prev = Some (edom, domloc) }
                  ) in
              (* We don't care about the produced context, since its checked length is wrong.  We want just one cube of variables, the total raw length added to the previous one, and the leftover telescope.  *)
              let (Wrap (xs, State { xctx = _; plus = af; tele = rest; prev = last })) =
                Build.build_left k { build } (State { xctx = lctx; plus = Zero; tele = doms; prev })
              in
              match rest with
              | Ext (_, _, { loc; _ }, _) ->
                  fatal ?loc (Invalid_higher_function "too many domains for the dimension")
              | Same _ -> fatal (Invalid_higher_function "too many domains for the dimension")
              | Emp -> (
                  (* Since the leftover telescope is empty, the raw context at its end, which is the context of the codomain, is equal to the current raw context. *)
                  let cdoms =
                    CubeOf.build k { build = (fun s -> Hashtbl.find domstbl (SFace_of s)) } in
                  let _, binds =
                    dom_vars ctx modality
                      (CubeOf.mmap { map = (fun _ [ x ] -> eval_term (Ctx.env lctx) x) } [ cdoms ])
                  in
                  let xsv = Variables (D.zero, D.zero_plus k, xs) in
                  let newctx = Ctx.vis ctx modality D.zero (D.zero_plus k) xs binds af in
                  let ccod =
                    match extras with
                    (* We likewise check the codomain against universe 0. *)
                    | [] -> check Kinetic newctx cod (universe mode D.zero)
                    (* If there are more variables sharing the primary domain, the codomain is the pi-type whose only domain is that shared one.  There can't have been any boundary domains, since then those variables would need their own. *)
                    | y :: extras -> (
                        match Raw.fwn_of_tel doms with
                        | Suc Zero -> group newctx (Same (y, Emp)) last extras cod
                        | _ ->
                            fatal ?loc:y.loc
                              (Invalid_higher_function
                                 "a primary domain with boundaries can't be shared by several variables")
                        ) in
                  with_loc cod.loc @@ fun () ->
                  Reporter.try_with ~fatal:(fun d ->
                      match d.message with
                      | No_such_level _ ->
                          fatal ?loc:d.explanation.loc
                            (Invalid_higher_function "invalid codomain scope")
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
                                    fatal (Invalid_higher_function "invalid codomain weirdness"))
                          in
                          (* The value of this argument must be read back and abstracted over the appropriate variables, namely the modal filtering of its face of the cube of variables. *)
                          let s = sface_of_tface s in
                          let (Filter_sface (fb, sfilter)) = Modality.filter_sface nfilter s in
                          let codxs = sub_variables fb xsv in
                          let (Any_ctx codctx) =
                            Ctx.variables_vis ctx modality codxs (CubeOf.subcube fb binds) in
                          let body = readback_at Kinetic codctx tm (Lazy.force ty) in
                          [ cod; Term.Lam (codxs, dom_sface s, sfilter, body) ] in
                        TubeOf.pmap { map } [ tyargs ] (Cons (Cons Nil)) in
                      (* We build the cube of codomains by reading back the lower-dimensional ones in a context extended by the appropriate partial cube of variables, and adding the top-dimensional one. *)
                      let cods =
                        let build : type m. (m, n) sface -> (m, dom * modality * mode * b) CodFam.t
                            =
                         fun s ->
                          match pface_of_sface s with
                          | `Proper t -> (
                              let (Filter_sface (fb, sfilter)) = Modality.filter_sface nfilter s in
                              let (Any_ctx codctx) =
                                Ctx.variables_vis ctx modality (sub_variables fb xsv)
                                  (CubeOf.subcube fb binds) in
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
                               doms = Modal (modality, plus, cdoms);
                               cods;
                             },
                           piargs )
                        : (mode, b, kinetic) term)) in
            (realize status (group ctx doms None extras cod), universe mode D.zero))
    | App _, _ ->
        (* If there's at least one application, we slurp up all the applications and then iterate through them. *)
        let fn, args = spine { value = Synth tm.value; loc = tm.loc } in
        let stm, sty = synth_or_check_apps ctx fn args None in
        (realize status stm, sty)
    | Act (str, spec, Some { value = Synth x; loc }), _ ->
        let x = { value = x; loc } in
        let mode = Ctx.mode ctx in
        (* Whether the degeneracy is allowed, and whether it locks the context, depend only on the directions it degenerates, which are named by letters. *)
        let (Wrap degenerated) = spec_degenerated spec in
        if not (Modal.Mode.allows_dims (Ctx.mode ctx) degenerated) then
          fatal (Nonparametric_mode_degeneracy (str.value, mode));
        let (Maybe_locked (lctx, plus_src, cell)) =
          Ctx.maybe_lock_dims ctx (Modalcell.parametric_locker mode) degenerated in
        (* We pass on the "nosynth" error, so that we can look through multiple degeneracies before noticing a nonsynthesizing term. *)
        let sx, ety = synth ?nosynth Kinetic lctx x in
        let ex = eval_term (Ctx.env lctx) sx in
        (* Now we can interpret the degeneracy on the dimension of its argument. *)
        let (Full_tube etyargs) = get_tyargs ety "type of argument of degeneracy" in
        let (Any_deg fa) =
          with_loc x.loc @@ fun () -> deg_of_spec_arg str.value spec (TubeOf.inst etyargs) in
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
    | AscLam ({ value = x; loc = _ }, modality, dom, body), _ -> (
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
                      Snoc (args, Arg (filter, arg, ins_zero D.zero)),
                      fun tm -> hyp (Lam (xs, D.zero, Modality.filter_zero modality, tm)) ) in
            let cbody, scod = synth newstatus newctx body in
            let ty =
              eval_term (Ctx.env ctx)
                (pi
                   (singleton_variables D.zero (View.hinted x edom))
                   (Modal (modality, plus, cdom))
                   (readback_val newctx scod)) in
            (Lam (xs, D.zero, filter, cbody), ty))
    | Let { modality; tm = v; pattern = pat; body }, _ ->
        (* The synthesized type of the body will be the type of the let-binding, so we pass in the 'synthed' callback. *)
        let ctm, Not_none ety =
          synth_or_check_let ?nosynth ?synthed status ctx pat modality v body None in
        (* The synthesized type of the body is also correct for the whole let-expression, because it was synthesized in a context where the variable is bound not just to its type but to its value, so it doesn't include any extra level variables (i.e. it can be silently "strengthened"). *)
        (ctm, ety)
    (* A match against a tuple pattern in synthesizing position, where there is no goal to refine, doesn't refine anything (see split_unrefined). *)
    | Split { tm; window; labels; xs; body; sort = `Explicit motive; highers }, Potential _ ->
        synth_dep_split ?synthed status ctx tm window labels xs body highers motive
    | ( Split { tm; window; labels; xs; body; sort = (`Implicit | `Nondep) as sort; highers },
        Potential _ ) ->
        (match sort with
        | `Implicit -> emit ?loc:tm.loc (Code.Split_wont_refine "match in synthesizing position")
        | `Nondep -> ());
        let (Wrap window) = get_window (Ctx.mode ctx) window in
        let prepared = prepare_split ctx window tm labels xs in
        let ctm, Not_none ety =
          check_or_synth_split_unrefined ?synthed status ctx body prepared None in
        check_highers highers;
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
    | (Match _ | Split _), Kinetic ->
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
        (Term.Meta (meta, Kinetic), svty)
    | Match { tm; window; sort = `Explicit motive; branches; refutables = _; highers }, Potential _
      -> synth_dep_match ?synthed status ctx tm window branches highers motive
    | Match { tm; window; sort = `Implicit; branches; refutables = _; highers }, Potential _ ->
        emit (Matching_wont_refine ("match in synthesizing position", None));
        synth_nondep_match ?synthed status ctx tm window branches highers None
    | Match { tm; window; sort = `Nondep i; branches; refutables = _; highers }, Potential _ ->
        synth_nondep_match ?synthed status ctx tm window branches highers i
    | Fail e, _ -> fatal e
    (* If we're using the synthesized type of an argument as an implicit first argument: *)
    | ImplicitSApp (fn, apploc, arg), _ -> (
        (* We synthesize both function and argument *)
        let sfn, sfnty = synth Kinetic ctx fn in
        let sarg, sargty = synth Kinetic ctx arg in
        (* We read back the synthesized type, so we can put it as the first argument in the generated term. *)
        let cargty = readback_val ctx sargty in
        match view_type sfnty "ImplicitSApp" with
        | Canonical (_, Pi { x = _; filter; doms; cods }, ins, tyargs) -> (
            let Eq = eq_of_ins_zero ins in
            let modality = Modality.filter_modality filter in
            (* Only 0-dimensional non-modal applications are allowed, and the first argument must be a type. *)
            match
              ( D.compare (CubeOf.dim doms) D.zero,
                view_type (CubeOf.find_top doms) "ImplicitSApp argument",
                Modality.compare_id modality )
            with
            | Eq, Canonical (_, UU _, _, _), Eq ->
                (* We build the implicit application term and its type. *)
                let new_sfn =
                  locate_opt fn.loc
                    (Term.App
                       ( Kinetic,
                         sfn,
                         BindCube.dim cods,
                         filter,
                         Modal (Modality.id mode, plus_no_lock mode, CubeOf.singleton cargty) ))
                in
                let new_sty = tyof_app cods tyargs filter (CubeOf.singleton sargty) in
                (* And then apply to the argument.  We apply the term we already synthesized for it,
                   rather than elaborating it all over again: the argument can itself be an
                   ImplicitSApp, and elaborating each one twice would make a nest of them take
                   exponential time. *)
                let ((stm, sty) : (mode, b, kinetic) term * (mode, kinetic) value) =
                  match view_type new_sty "ImplicitSApp" with
                  | Canonical (_, Pi { x = _; filter; doms; cods }, ins, tyargs) -> (
                      let Eq = eq_of_ins_zero ins in
                      let modality = Modality.filter_modality filter in
                      match (D.compare (CubeOf.dim doms) D.zero, Modality.compare_id modality) with
                      | Eq, Eq -> (
                          (* The domain is the type we just supplied, so this can only fail if the
                             function's type isn't of the expected shape. *)
                          match equal_val ctx sargty (CubeOf.find_top doms) with
                          | Ok () ->
                              let earg = eval_term (Ctx.env ctx) sarg in
                              ( Term.App
                                  ( Kinetic,
                                    new_sfn.value,
                                    BindCube.dim cods,
                                    filter,
                                    Modal
                                      (Modality.id mode, plus_no_lock mode, CubeOf.singleton sarg)
                                  ),
                                tyof_app cods tyargs filter (CubeOf.singleton earg) )
                          | Error why ->
                              fatal ?loc:arg.loc
                                (Unequal_synthesized_type
                                   {
                                     got = PVal (ctx, sargty);
                                     expected = PVal (ctx, CubeOf.find_top doms);
                                     which = None;
                                     why;
                                   }))
                      | _ ->
                          fatal ?loc:fn.loc
                            (Anomaly "second argument of an ImplicitSApp is not ordinary"))
                  | _ ->
                      fatal ?loc:fn.loc
                        (Applying_nonfunction_nontype
                           (PTerm (ctx, new_sfn.value), PVal (ctx, new_sty))) in
                ignore apploc;
                (realize status stm, sty)
            | _, _, Neq -> fatal ?loc:fn.loc (Unimplemented "nonidentity modality in ImplicitSApp")
            | Eq, _, _ ->
                fatal ?loc:fn.loc (Anomaly "first argument of an ImplicitSMap is not of type Type")
            | Neq, _, _ ->
                fatal ?loc:fn.loc (Dimension_mismatch ("ImplicitSApp", CubeOf.dim doms, D.zero)))
        | _ ->
            fatal ?loc:fn.loc (Applying_nonfunction_nontype (PTerm (ctx, sfn), PVal (ctx, sfnty))))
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
                            (* A step is checked only in the orientation it is marked with: forwards unless marked as reversed. *)
                            match dir with
                            | `Reversed -> reversed ()
                            | `Plain -> forward ())
                        | None -> (
                            with_loc z.loc @@ fun () ->
                            match equal_at ctx ny.tm ez ty with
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
    (mode, a, b) Ctx.t ->
    (mode, b, kinetic) term located ->
    (mode, kinetic) value ->
    a check located ->
    (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list ->
    (mode, b, kinetic) term * (mode, kinetic) value =
 fun ctx sfn sty fn args ->
  (* To determine what to do, we inspect the (fully instantiated) *type* of the function being applied.  Failure of view_type here is really a bug, not a user error: the user can try to check something against an abstraction as if it were a type, but our synthesis functions should never synthesize (say) a lambda-abstraction as if it were a type. *)
  let asfn, aty, afn, aargs =
    match view_type sty "synthesizing application spine" with
    (* The obvious thing we can "apply" is an element of a pi-type. *)
    | Canonical (_, Pi { x = _; filter; doms; cods }, ins, tyargs) ->
        let Eq = eq_of_ins_zero ins in
        synth_app ctx filter sfn doms cods tyargs fn args
    (* We can also "apply" a higher-dimensional *type*, leading to a (further) instantiation of it.  Here the number of arguments must exactly match *some* integral instantiation. *)
    | Canonical (_, UU _, _, tyargs) -> synth_inst ctx sfn tyargs fn args
    (* Something that synthesizes a type that isn't a pi-type or a universe cannot be applied to anything, but this is a user error, not a bug. *)
    | _ ->
        fatal ?loc:sfn.loc (Applying_nonfunction_nontype (PTerm (ctx, sfn.value), PVal (ctx, sty)))
  in
  (* synth_app and synth_inst fail if there aren't enough arguments.  If they used up all the arguments, we're done; otherwise we continue with the rest of the arguments. *)
  match aargs with
  | [] -> (asfn.value, aty)
  | _ :: _ ->
      with_loc asfn.loc (fun () ->
          Annotate.ctx Kinetic ctx afn;
          Annotate.ty ctx aty;
          Annotate.tm ctx asfn.value);
      synth_apps ctx asfn aty afn aargs

(* This is a common subroutine for synth_app and synth_inst that picks up a whole cube of arguments and checks their types.  The checked arguments are evaluated lazily, since often their values aren't needed (e.g. if the codomain is non-dependent).  Since in one case we need a cube of lazy values and the other case a cube of normals, we let the caller choose, given each lazy value and its type. *)
and synth_arg_cube : type dom modality mode a b n c.
    not_enough:Reporter.Code.t ->
    which:string ->
    (mode, a, b) Ctx.t ->
    (dom, modality, mode) Modality.t ->
    ((dom, kinetic) lazy_eval -> (dom, kinetic) value -> c) ->
    (n, (dom, kinetic) value) CubeOf.t ->
    Asai.Range.t option
    * a check located
    * (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list ->
    ((n, dom, modality, mode, b, kinetic) modal_term_cube * (n, c) CubeOf.t)
    * (Asai.Range.t option
      * a check located
      * (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list) =
 fun ~not_enough ~which ctx modality choose doms (sfnloc, fn, args) ->
  (* Based on the dimension of the application and whether the first argument is implicit, decide whether we are taking a whole cube of arguments or only one argument with the boundary synthesized from it. *)
  let module TakenArgs = struct
    type t =
      | Take
      | Given :
          Asai.Range.t option * (n, 'k, 'nk) D.plus * (D.zero, 'nk, 'nk, dom normal) TubeOf.t
          -> t
  end in
  let n = CubeOf.dim doms in
  let (Locked (plus, lctx)) = Ctx.lock ctx modality in
  let taken_args : TakenArgs.t =
    match (args, D.compare_zero n, Endpoints.totally_nullary n) with
    | [], _, _ -> fatal not_enough
    (* If the first argument is implicit, or if the cube would have only one element (i.e. it is 0-dimensional or consists entirely of nullary dimensions) take a whole cube. *)
    | (_, _, { value = `Implicit; _ }) :: _, Pos _, false | _, Zero, _ | _, _, true -> Take
    (* Otherwise, the first argument must be explicit and synthesizing. *)
    | (_, { value = Some (Synth toptm); loc }, { value = `Explicit; _ }) :: _, Pos _, false
      when synth_has_synth toptm -> (
        (* We synthesize its type, extract the instantiation arguments, and store them to fill in the boundary arguments. *)
        let _, argty = synth Kinetic lctx (locate_opt loc toptm) in
        let (Full_tube argtyargs) = get_tyargs argty "primary argument" in
        (* A function of one dimension can be applied to a primary argument of a *higher* dimension, since a cube is also a square.  So we require only that the dimension of argtyargs factors through the application dimension. *)
        match D.factor (TubeOf.inst argtyargs) (CubeOf.dim doms) with
        | Some (Factor nk) -> Given (loc, nk, argtyargs)
        | None ->
            fatal ~severity:Asai.Diagnostic.Error ?loc
              (Insufficient_dimension
                 { needed = CubeOf.dim doms; got = TubeOf.inst argtyargs; which }))
    | (_, { loc; _ }, { value = `Explicit; _ }) :: _, Pos _, false ->
        fatal ?loc (Nonsynthesizing ("primary argument with implicit " ^ which ^ " boundaries"))
  in
  (* Pick up the right number of arguments for the dimension, leaving the others for a later call to synth_app.  Then check each argument against the corresponding type in "doms", instantiated at the appropriate evaluated previous arguments, and evaluate it lazily, producing Cubes of checked terms and lazy values.  Since each argument has to be checked against a type instantiated at the *values* of the previous ones, we also store those in a hashtable as we go, forcing them only when they are used to instantiate such a type.  We thread the leftover arguments through the cube iteration in a mutable reference. *)
  let eargtbl = Hashtbl.create 10 in
  let state = ref (sfnloc, fn, args) in
  let first = ref true in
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
                  with_loc toploc (fun () ->
                      match equal_val lctx (Lazy.force ety) ty with
                      | Ok () -> ()
                      | Error why ->
                          fatal
                            (Unequal_synthesized_boundary
                               {
                                 face = fa;
                                 got = PVal (lctx, Lazy.force ety);
                                 expected = PVal (lctx, ty);
                                 why;
                               }));
                  let ctm = readback_at Kinetic lctx etm (Lazy.force ety) in
                  (ctm, ready (Val etm))
              (* Otherwise, we pull an argument of the appropriate implicitness, check it against the correct type. *)
              | _ ->
                  let tm =
                    match ts with
                    | [] -> with_loc loc @@ fun () -> fatal not_enough
                    | (l, t, ({ value = i; loc } as impl)) :: ts ->
                        (match (is_id_sface fa, i) with
                        | Some _, `Implicit ->
                            fatal ?loc
                              (Unexpected_implicitness
                                 ( `Implicit,
                                   "argument",
                                   "expecting explicit primary " ^ which ^ " argument" ))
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
                    | Some value -> { value; loc = tm.loc }
                    | None -> fatal ?loc:tm.loc Invalid_nullary_application in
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
    (mode, a, b) Ctx.t ->
    (dom, modality, mode, k, n) Modality.filter_dim ->
    (mode, b, kinetic) term located ->
    (k, (dom, kinetic) value) CubeOf.t ->
    (n, mode * modality * dom) BindCube.t ->
    (D.zero, n, n, mode normal) TubeOf.t ->
    a check located ->
    (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list ->
    (mode, b, kinetic) term located
    * (mode, kinetic) value
    * a check located
    * (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list =
 fun ctx filter sfn doms cods tyargs fn args ->
  let (cargs, eargs), (newloc, newfn, rest) =
    synth_arg_cube ~not_enough:Not_enough_arguments_to_function
      ~which:"higher-dimensional application" ctx (Modality.filter_modality filter)
      (fun etm _ -> etm)
      doms (sfn.loc, fn, args) in
  (* Evaluate cod at these lazily evaluated arguments and instantiate it at the appropriate values of tyargs. *)
  let output = tyof_app_lazy cods tyargs filter eargs in
  ( { value = Term.App (Kinetic, sfn.value, BindCube.dim cods, filter, cargs); loc = newloc },
    output,
    newfn,
    rest )

(* Pick up enough arguments to form a tube for instantiating a higher-dimensional type by a single direction, and return the result along with the remaining arguments not yet picked up.  *)
and synth_inst : type mode a b n.
    (mode, a, b) Ctx.t ->
    (mode, b, kinetic) term located ->
    (D.zero, n, n, mode normal) TubeOf.t ->
    a check located ->
    (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list ->
    (mode, b, kinetic) term located
    * (mode, kinetic) value
    * a check located
    * (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list =
 fun ctx sfn tyargs fn args ->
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
      let (Has_singleton_len l) = singleton_len k in
      let doms = TubeOf.to_cube_bwv l tyargs1 in
      let idm = Modality.id (Ctx.mode ctx) in
      (* We thread the leftover arguments through the vector iteration in a mutable reference. *)
      let state = ref (sfn.loc, fn, args) in
      let cargs, nargs =
        match Bwv.length doms with
        | Nat (Suc _) ->
            let [ cargs; nargs ] =
              Bwv.pmap
                (fun [ doms ] ->
                  let (Modal (Path (Zero, _), Plus_lock (Zero _, Zero), cargs), eargs), s =
                    synth_arg_cube ~not_enough:Not_enough_arguments_to_instantiation
                      ~which:"instantiation" ctx idm
                      (fun etm ty -> { tm = force_eval_term etm; ty = Lazy.from_val ty })
                      doms !state in
                  state := s;
                  [ (cargs : (nminusone, (mode, b, kinetic) term) CubeOf.t); eargs ])
                [ doms ] (Cons (Cons Nil)) in
            (cargs, nargs)
        | Nat Zero -> (
            (* If instantiating a nullary dimension, we expect a single . argument. *)
            match args with
            | (l, ({ value = None; _ } as arg), i) :: rest ->
                state := (l, locate_opt l (Synth (App (fn, arg, i))), rest);
                (Emp, Emp)
            | (_, { value = Some _; loc }, _) :: _ -> fatal ?loc Expected_nullary_application
            | [] -> fatal Not_enough_arguments_to_instantiation) in
      let newloc, newfn, rest = !state in
      (* The synthesized type *of* the instantiation is itself a full instantiation of a universe, at the instantiations of the type arguments at the evaluated term arguments.  This is computed by tyof_inst. *)
      let cargs = TubeOf.of_cube_bwv m l msuc cargs in
      let nargs = TubeOf.of_cube_bwv m l msuc nargs in
      ( { value = Term.Inst (Kinetic, sfn.value, cargs); loc = newloc },
        tyof_inst (Ctx.mode ctx) tyargs nargs,
        newfn,
        rest )

(* If the head of an application spine doesn't fully synthesize, i.e. it is a possibly-degenerated abstraction, we inspect the arguments and ascriptions in the abstraction to see if we can get types for all the arguments.  Then we can try to synthesize the body of the abstraction, or check it if we are checking the whole application against a (non-dependent) output type. *)
and synth_or_check_apps : type mode a b.
    (mode, a, b) Ctx.t ->
    a check located ->
    (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list ->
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
  | _, (_, None) -> fatal (Nonsynthesizing "degeneracy of placeholder function")
  | _, (ss, Some fn) -> (
      let (Any_deg s) =
        compose_actions ss <|> Unimplemented "typechecking degenerated higher-dimensional redices"
      in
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
    (Asai.Range.t option * a check option located * [ `Implicit | `Explicit ] located) list ->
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
          dom = Some (modality, Some dom);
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
          (Lam (xs, D.zero, Modality.filter_zero modality, cbody), scod))
  (* If there are arguments left, and the head is a normal explicit abstraction (no higher abstractions are allowed), and the application is also explicit (but might be higher-dimensional, if there is a degeneracy), we try synthesizing a type from the argument. *)
  | ( Lam { name; cube = { value = `Normal; _ }; implicit = `Explicit; dom = None; body },
      (_, arg, { value = `Explicit; _ }) :: args ) -> (
      match arg.value with
      | Some (Synth sarg) ->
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
          (Lam (xs, D.zero, Modality.filter_zero idm, cbody), scod)
      | None -> fatal ?loc:arg.loc Invalid_nullary_application
      | _ ->
          let extra_remarks = [ Asai.Diagnostic.loctext ?loc:arg.loc "argument" ] in
          fatal ?loc:fn.loc ~extra_remarks
            (Nonsynthesizing "head of application spine and corresponding argument"))
  | _ ->
      fatal ?loc:fn.loc (Nonsynthesizing "head of higher-dimensional or implicit application spine")

(* Check a list of terms against the domain types specified in an iterated pi-type, evaluating the latter in a supplied environment and in the context of the previously checked terms, and instantiating them at values given in a vector of tubes.  Returns the resulting output value of the iterated pi-type, and a list of the checked term cubes with their boundaries.  This is used to check constructor applications; see its description in context of the call to it above during typechecking of a constructor.

   It may seem that this could be unified with synth_apps, since we in both cases we have the type of an iterated function and we're checking a list of arguments against its domain types to synthesize an output type.  This would be true if all functions and constructors were zero-dimensional; but in the higher-dimensional case the boundary arguments to a constructor are taken from the type it's being checked against rather than from supplied arguments or their synthesized types, and this process is different enough that forcing them into the same function isn't worth it. *)
and check_at_pi : type mode n a c e.
    Constr.t ->
    (mode, a, e) Ctx.t ->
    n D.t ->
    (* The constructor's function-type, applied to the arguments checked so far. *)
    (mode, kinetic) value ->
    (* This list of arguments to check, each a top-dimensional term preceded by the boundary terms supplied for it (if any), must have the same length *)
    (a check located * [ `Explicit | `Implicit ] located) list ->
    (* as this vector of tubes. *)
    ((D.zero, n, n, (mode, kinetic) modal_value) TubeOf.t, c) Vec.t ->
    (mode, kinetic) value * (n, mode, e, kinetic) any_modal_term_cube list =
 fun c ctx n fnty tms tyargs ->
  match (tms, tyargs) with
  | [], [] -> (fnty, [])
  | (_, impl) :: _, tyargs :: tyargs_rest -> (
      (* The constructor's function-type value must be a pi-type.  Its domain cube contains the argument type of the constructor already evaluated at the parameters and the previously checked argument values (at all the faces of the modally filtered dimension k of the ambient dimension n); we instantiate its top at the corresponding arguments of the lower-dimensional versions of the constructor, check the user-supplied argument value against it in the modally locked context, and continue with the codomain applied to the checked argument cube. *)
      let (Viewed_pi { x = _; filter; doms; cods }) = view_pi "check_at_pi" n fnty in
      let modality = Modality.filter_modality filter in
      let (Locked (eplus, lctx)) = Ctx.lock ctx modality in
      let tyarg = modal_boundary_tube "check_at_pi" n filter doms tyargs in
      (* The user may have supplied the redundant boundary arguments as documentation.  If so, there must be exactly one for each face, and we check each against the type of the corresponding boundary value and verify that it agrees with that value.  We consume them from a mutable reference as the tube traversal below visits the faces in order, exactly as synth_arg_cube consumes the boundary arguments of a higher-dimensional function application. *)
      let args = ref tms in
      let ctms =
        TubeOf.mmap
          {
            map =
              (fun fa [ t ] ->
                (match impl.value with
                | `Explicit -> ()
                | `Implicit -> (
                    match !args with
                    | [] -> fatal Not_enough_arguments_to_constructor
                    | (_, { value = `Explicit; loc }) :: _ ->
                        fatal ?loc
                          (Unexpected_implicitness
                             ( `Explicit,
                               "argument",
                               "expecting implicit argument of constructor " ^ Constr.to_string c ))
                    | (utm, { value = `Implicit; _ }) :: rest -> (
                        args := rest;
                        (* Since the checked term doesn't use the supplied boundary (see below), if it is wrong we can just go on. *)
                        Reporter.mortalize ~fallback:(fun () -> ()) @@ fun () ->
                        let uty = Lazy.force t.ty in
                        let uctm = check Kinetic lctx utm uty in
                        let uetm = eval_term (Ctx.env lctx) uctm in
                        match equal_at lctx uetm t.tm uty with
                        | Ok () -> ()
                        | Error why ->
                            fatal ?loc:utm.loc
                              (Unequal_boundary_argument
                                 {
                                   face = sface_of_tface fa;
                                   got = PNormal (lctx, { tm = uetm; ty = t.ty });
                                   expected = PNormal (lctx, t);
                                   why;
                                 }))));
                (* Either way, the checked term keeps the boundary read back from the type, so that supplying it as documentation can't change the elaborated term. *)
                readback_nf lctx t);
          }
          [ tyarg ] in
      match !args with
      | [] ->
          fatal
            (Wrong_number_of_arguments_to_constructor (c, -Fwn.to_int (Vec.length tyargs_rest) - 1))
      | (_, { value = `Implicit; loc }) :: _ ->
          fatal ?loc
            (Unexpected_implicitness
               ( `Implicit,
                 "argument",
                 "expecting explicit primary argument of constructor " ^ Constr.to_string c ))
      | (tm, { value = `Explicit; _ }) :: rest ->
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
          let out, newargs = check_at_pi c ctx n cod rest tyargs_rest in
          (out, Modal (filter, eplus, TubeOf.plus_cube ctms (CubeOf.singleton ctm)) :: newargs))
  | _ ->
      fatal
        (Wrong_number_of_arguments_to_constructor
           (c, List.length tms - Fwn.to_int (Vec.length tyargs)))

(* Given a context and a raw telescope, we can check it to produce a checked telescope, a new context extended by that telescope, and a function for extending other contexts by that telescope.  The previous entry is given in case the first one shares its type.  A type in the telescope that fails to typecheck is recorded as Failed, and its variable is bound in the context as a free variable whose type is a failed type, so that later types in the telescope that need to inspect it fail silently while the others can still be checked.  Since its failed variables are still free variables, the resulting context can also be used for checking terms that are to be abstracted over the telescope. *)
and check_tel : type mode a b c ac.
    (mode, a, b) Ctx.t ->
    ?prev:(mode, b) tel_prev ->
    (a, c, ac) Raw.tel ->
    (mode, a, b, c, ac) checked_tel =
 fun ctx ?prev tel ->
  match tel with
  | Emp -> Checked_tel (Emp, ctx)
  | Ext (x, modality, ty, tys) -> (
      match Modality.of_name_tgt (Ctx.mode ctx) modality.value with
      | Error e -> modality_fatal "checking a telescope" (e :> modality_error)
      | Ok (Wrap modality) ->
          if not (Modality.tangible modality) then fatal (Intangible_modality modality);
          let (Locked (plus, lctx)) = Ctx.lock ctx modality in
          (* The type is recorded as Failed if it fails to typecheck, or if it typechecks with a failed part that evaluating it needs to inspect right away. *)
          let (cty, ety), argrec, occurrences =
            Positivity.scope ~merge:false @@ fun () ->
            Reporter.mortalize ~fallback:(fun () ->
                (Term.Failed Kinetic, failed_type (Modality.src modality)))
            @@ fun () ->
            let cty = check Kinetic lctx ty (universe (Modality.src modality) D.zero) in
            (cty, eval_term (Ctx.env lctx) cty) in
          (* Each argument type gets its own occurrence-analysis scope, since whether the occurrences in it are direct depends on the type: they are, if the type is exactly an instance of a family currently being defined and that instance is the only occurrence in it.  We ask the *evaluated* type, so that a type which reduces to such an instance, e.g. through a let-bound variable, counts as one too.  A family bound by "let rec", though, is a metavariable that is already defined (to a placeholder) while its own body is being checked, so we cannot recognize it here, and its occurrences are conservatively indirect. *)
          let instance =
            match ety with
            | Neu { head = Live (Const { name; _ }); _ } ->
                Constant.Map.mem name (Positivity.beingdefined ())
            | _ -> false in
          Positivity.record (Positivity.argument_type ~instance ~occurrences argrec);
          check_tel_ext ctx (Tel_prev (modality, plus, cty, ety)) x.value tys)
  | Same (x, tys) -> (
      match prev with
      | Some prev -> check_tel_ext ctx prev x.value tys
      | None -> fatal (Anomaly "Same at the start of a telescope"))

(* Extend the context by a variable of an already-checked type, and go on checking the rest of the telescope.  If the next entry shares that type, its checked type is the weakening of this one behind the lock, while its evaluated type is the same.  If the type failed, the variable has a failed type, which any later ones that share it share too. *)
and check_tel_ext : type mode a b c ac.
    (mode, a, b) Ctx.t ->
    (mode, b) tel_prev ->
    string option ->
    (a N.suc, c, ac) Raw.tel ->
    (mode, a, b, c Fwn.suc, ac) checked_tel =
 fun ctx (Tel_prev (modality, plus, cty, ety)) x tys ->
  let _, newnfs = dom_vars ctx modality (CubeOf.singleton ety) in
  let newctx = Ctx.cube_vis ctx modality x newnfs in
  let next =
    match tys with
    | Same _ ->
        let (Locked (newplus, _)) = Ctx.lock newctx modality in
        let plus_tgt = plus_with_locks_of_dim_plus_lock D.zero modality newplus in
        Some (Tel_prev (modality, newplus, weaken_gen plus cty plus_tgt, ety))
    | _ -> None in
  let (Checked_tel (ctys, ctx)) = check_tel newctx ?prev:next tys in
  Checked_tel (Ext (x, Modal (modality, plus, cty), ctys), ctx)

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
              | Some (modality, Some dom) -> (
                  match synth_mode dom with
                  | Some (Wrap dmode) -> (
                      match Modality.of_name_src modality.value dmode with
                      | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
                      | Error _ -> None)
                  | None -> None)
              | Some (_, None) | None -> None))
      (* We can't tell the mode of a struct from its terms, since they could be modally annotated, and the information about those annotations is contained in the record type it checks against. *)
      | Struct (_, _) -> None
      (* We can't tell the mode of a constructor from those of its arguments, since it might have modal arguments, and that information is contained in the datatype it checks against. *)
      | Constr (_, _) | Numeral _ | Empty_co_match -> None
      (* In principle, we could synthesize the mode of a datatype as soon as it has some constructor with an argument, perhaps modally annotated.  However, this seems unlikely to be very useful, so we punt for now, and similarly for other canonical types.  *)
      | Data _ | Codata _ | Record _ | SelfRecord _ -> None
      | Refute (_, _) -> None
      | Hole _ -> None
      | Realize _ -> None
      | ImplicitApp (_, _, _) -> None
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
      | Synth (Pi (_, modality, dom, cod)) -> (
          match synth_mode cod with
          | Some mode -> Some mode
          | None -> (
              match synth_mode dom with
              | Some (Wrap dmode) -> (
                  match Modality.of_name_src modality.value dmode with
                  | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
                  | Error _ -> None)
              | None -> None))
      | Synth (HigherPi (_, modality, dom, cod)) -> (
          match synth_mode (locate_opt cod.loc (Synth cod.value)) with
          | Some mode -> Some mode
          | None -> (
              match synth_mode (locate_opt dom.loc (Synth dom.value)) with
              | Some (Wrap dmode) -> (
                  match Modality.of_name_src modality.value dmode with
                  | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
                  | Error _ -> None)
              | None -> None))
      | Synth (InstHigherPi (_, doms, _, cod)) -> (
          match synth_mode cod with
          | Some mode -> Some mode
          | None -> synth_mode_tel doms)
      (* The mode of an application is always the mode of the function *)
      | Synth (App (fn, _, _)) -> synth_mode fn
      | Synth (Asc (tm, ty)) -> (
          match synth_mode ty with
          | Some mode -> Some mode
          | None -> synth_mode tm)
      | Synth (AscLam (_, modality, dom, body)) -> (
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
      | Synth (Let { body; _ }) -> synth_mode body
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
      | Synth (Split { body; _ }) -> synth_mode body
      | Synth (Fail _) -> None
      | Synth (ImplicitSApp (fn, _, _)) -> synth_mode (locate_opt fn.loc (Synth fn.value))
      | Synth (SFirst (_, _)) -> None
      | Synth (Calc (_, _)) -> None)

and synth_mode_tel : type a b ab. (a, b, ab) Raw.tel -> Modal.Mode.wrapped option = function
  | Emp -> None
  | Same (_, tel) -> synth_mode_tel tel
  | Ext (_, modality, ty, tel) -> (
      match synth_mode ty with
      | Some (Wrap dmode) -> (
          match Modality.of_name_src modality.value dmode with
          | Ok (Wrap modality) -> Some (Wrap (Modality.tgt modality))
          | Error _ -> None)
      | None -> synth_mode_tel tel)
