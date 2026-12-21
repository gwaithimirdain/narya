open Bwd
open Bwd.Infix
open Dim
open Modal
open Util
open Tbwd
open Tctx
open Term
open Monad.Ops (Monad.Maybe)

let other = (`Other, `Other)

(* Fibrancy fields *)

(* The names of the fibrancy fields. *)

let ([ ftrr; fliftr; ftrl; fliftl ] : (Hott.dim Field.t, Fwn.four) Vec.t) =
  Vec.map (fun x -> Field.intern x Hott.dim) [ "trr"; "liftr"; "trl"; "liftl" ]

(* The corecursive fibrancy fields, one for each direction that has fibrancy: the field of a direction gives the fibrancy of the instantiations of a type in that direction.  The transport and lifting fields are only in the direction of higher observational type theory, but fibrancy is preserved by instantiation in every direction.  These are read off from the definition of isFibrant when it is bootstrapped: they are its higher fields other than the four above, each of which has the dimension of a single direction. *)
type id_field = Id_field : 'k is_singleton * 'k Field.t -> id_field

let id_fields : id_field list ref = ref []

(* The 'id' field whose dimension is the given one, if any. *)
let id_field : type k. k D.t -> k Field.t option =
 fun k ->
  List.find_map
    (fun (Id_field (_, f)) : k Field.t option ->
      match D.compare (Field.dim f) k with
      | Eq -> Some f
      | Neq -> None)
    !id_fields

(* The direction of a dimension that consists of a single one. *)
let singleton_of_dim : type k. k D.t -> k is_singleton option =
 fun k ->
  match D.compare_zero k with
  | Zero -> None
  | Pos p -> (
      let (Is_suc (n, n_1, one)) = suc_pos p in
      match D.compare_zero n with
      | Pos _ -> None
      | Zero ->
          let Eq = D.plus_uniq n_1 (D.zero_plus (D.plus_right n_1)) in
          Some one)

(* Whether a field of isFibrant is one of the 'id' fields. *)
let is_id_field : type i. i Field.t -> bool =
 fun f ->
  List.exists
    (fun (Id_field (_, f')) ->
      match Field.equal f f' with
      | Eq -> true
      | Neq -> false)
    !id_fields

(* Whether a direction has fibrancy, i.e. an 'id' field. *)
let has_id_field : type g. g Dir.t -> bool =
 fun g ->
  List.exists
    (fun (Id_field (one, _)) ->
      let (Wrap g') = singleton_dir one in
      match Dir.compare g g' with
      | Eq -> true
      | Neq -> false)
    !id_fields

(* The types of the user-accessible, non-corecursive, fibrancy fields *)

(* We will later get these fields by typechecking the definition of "isFibrant" in parametric Narya.  That definition has a (non-fibrant) type as a parameter, so together with the self variable all of its fields are in a context of length two; and since the extension by the self variable is accounted for in the definition of Codatafield, what we get here is a context of length one.  However, in HOTT mode we consider (fibrant) types as *themselves* having fields, so the type itself should now act like the "self variable"; we will deal with this at the point of use by evaluating it in an environment with the fibrant type itself appearing for both the type parameter and the element of isFibrant.  The D.zero says that isFibrant is an ordinary (non-Gel) codatatype. *)

module Fields = struct
  type ('a, 'mode) t =
    ('mode * ('mode emp, ('mode id, D.zero) dim_entry) snoc * D.zero * D.zero * no_eta)
    CodatafieldAbwd.t
end

module FieldsMap = Mode.Map.Make (Fields)

let fields : unit FieldsMap.t ref = ref FieldsMap.empty

(* Computing the fibrancy fields on canonical type-formers *)

(* The dimension 'n of these Structfields is almost always 0, since it is the substitution dimension of the type being checked against, and canonical types are almost always defined to belong to the 0-dimensional universe.  The one exception, of course, is Gel/glue, where this is the gel dimension.  When n=0, we are proving isFibrant; when n is larger we're proving "refl isFibrant" or some higher version of it.  *)

(* Pi-types *)

(* In the case of pi-types, we can literally write the definition in Narya, typecheck it, and insert it here.  That makes it easier to get correct.  Thus, for now we leave this empty; it will be filled in after the parser is loaded. *)

module PiValues = struct
  type ('a, 'dom, 'modality, 'mode) t =
    ('mode
    * (D.zero
      * (('mode emp, ('modality, D.zero) dim_entry) snoc, ('mode id, D.zero) dim_entry) snoc
      * potential
      * no_eta))
    StructfieldAbwd.t
end

module PiValuesMap = Modality.Map.Make (PiValues)

let pi : unit PiValuesMap.t ref = ref PiValuesMap.empty

(* Glue types *)

module GlueValues = struct
  type ('a, 'mode) t =
    ('mode * (Hott.dim * 'mode glue_scope * potential * no_eta)) StructfieldAbwd.t
end

module GlueValuesMap = Mode.Map.Make (GlueValues)

let glue : unit GlueValuesMap.t ref = ref GlueValuesMap.empty

(* Contexts extended by some zero-dimensional unmodal variables, such as the boundary arguments of a fibrancy 'id' field. *)
type (_, _, _) zero_vars =
  | Zero_vars : ('mode, 'b, 'b) zero_vars
  | Suc_vars :
      ('mode, 'b, 'c) zero_vars
      -> ('mode, 'b, ('c, ('mode id, D.zero) dim_entry) snoc) zero_vars

(* A number of such variables, together with those variables as terms in the extended context. *)
type (_, _, _) zero_vars_of_len =
  | Zero_vars_of_len :
      ('mode, 'b, 'c) zero_vars * (('mode, 'c, kinetic) term, 'l) Bwv.t
      -> ('mode, 'b, 'l) zero_vars_of_len

let var_now : type mode b.
    mode Mode.t -> (mode, (b, (mode id, D.zero) dim_entry) snoc, kinetic) term =
 fun mode -> Var (Index (Now, id_sface D.zero, Modality.id mode, plus_with_no_locks mode))

let rec zero_vars_of_len : type mode b l. mode Mode.t -> l N.t -> (mode, b, l) zero_vars_of_len =
 fun mode l ->
  match l with
  | Nat Zero -> Zero_vars_of_len (Zero_vars, Emp)
  | Nat (Suc l) ->
      let (Zero_vars_of_len (z, xs)) = zero_vars_of_len mode (Nat l) in
      Zero_vars_of_len (Suc_vars z, Snoc (Bwv.map (weaken mode) xs, var_now mode))

let rec weaken_vars : type mode b c s.
    mode Mode.t -> (mode, b, c) zero_vars -> (mode, b, s) term -> (mode, c, s) term =
 fun mode z tm ->
  match z with
  | Zero_vars -> tm
  | Suc_vars z -> weaken mode (weaken_vars mode z tm)

let rec tctx_vars : type mode b c.
    mode Mode.t -> (mode, b) Tctx.t -> (mode, b, c) zero_vars -> (mode, c) Tctx.t =
 fun mode len z ->
  match z with
  | Zero_vars -> len
  | Suc_vars z -> Plusmap.Dom.suc (tctx_vars mode len z) (Dim (D.zero, Modality.id mode))

(* The variables of an 'id' field are named like those of isFibrant. *)
let id_var_names = [| "x"; "y"; "z"; "w"; "u"; "v"; "s"; "t"; "p"; "q" |]

let rec id_lams : type mode b c.
    mode Mode.t -> (mode, b, c) zero_vars -> (mode, c, potential) term -> (mode, b, potential) term
    =
 fun mode z body ->
  let rec depth : type c'. (mode, b, c') zero_vars -> int = function
    | Zero_vars -> 0
    | Suc_vars z -> depth z + 1 in
  match z with
  | Zero_vars -> body
  | Suc_vars z' ->
      let i = depth z - 1 in
      let name = if i < Array.length id_var_names then id_var_names.(i) else "x" ^ string_of_int i in
      id_lams mode z'
        (Lam (singleton_variables D.zero (`Named name), D.zero, Modality.filter_id mode D.zero, body))

(* Codata types *)

(* We compute these directly as terms.  This puts the onus on us to define them in a well-typed way, but we try our best to copy the definitions that can be given (and typechecked) internally using the higher coinductive isFibrant.  The outer laziness is only to delay them until we're inside Dim.Endpoints.run.  Eventually when the HOTT dimension is built-in and always present, that won't be necessary (but we will still need the LazyHigher wrapper around the 'id' field in some cases). *)

module Codata = struct
  type (_, _, _, _, _) t =
    | Fibrancy :
        ('mode, D.zero, 'g, 'n, 'nh, 'b, 'hb, 'et) codata_fibrancy
        -> ('mode, 'g, 'n, 'b, 'et) t

  (* We compute the fibrancy fields of a codatatype progressively field-by-field as the codatatype declaration is typechecked, starting with an empty one and adding to it. *)

  let empty : type mode g n b et.
      g D.t ->
      n D.t ->
      (mode, b) Tctx.t ->
      (potential, et) eta ->
      (mode, b, kinetic) term ->
      (mode, g, n, b, et) t =
   fun glue dim length eta ty ->
    let (Exists (type hb) (plusmap : (Hott.dim, b, hb, mode) plusmap)) =
      plusmap_exists Hott.dim length in
    (* Lifting lands in the degeneration of the codatatype by the direction of fibrancy, which is on the left of its dimension (see Act.deg_plus_to). *)
    let (Plus dimh) = D.plus dim in
    Fibrancy
      {
        evaldim = Eq;
        glue;
        dim;
        length;
        plusmap;
        ty;
        eta;
        dimh;
        trr = Emp;
        trl = Emp;
        liftr = Emp;
        liftl = Emp;
      }

  (* Given the typechecked version of a field, add the corresponding behavior of the fibrancy fields. *)
  let add_field : type mode g n b et.
      mode Mode.t ->
      (mode, g, n, b, et) t ->
      (mode * b * D.zero * g * et) CodatafieldAbwd.entry ->
      (mode, g, n, b, et) t =
   fun mode (Fibrancy (type nh hb) (f : (mode, D.zero, g, n, nh, b, hb, et) codata_fibrancy))
       (Entry (fld, Codatafield (_, adj, fld_plus_lock, fldty))) ->
    match fldty with
    | Higher _ ->
        let open Reporter in
        fatal ~severity:Asai.Diagnostic.Bug (Unimplemented "higher fields of transport")
    (* MODALTODO: Fibrancy is not yet meaningful for modal fields, so we drop them from the fibrancy computation. *)
    | Lower fld_ty -> (
        match Modalcell.compare_adjunction_id adj with
        | Neq -> Fibrancy f
        | Eq -> (
            let Eq = plus_lock_id fld_plus_lock in
            (* x is the index-zero variable. *)
            let x = Var (Index (Now, id_sface D.zero, Modality.id mode, plus_with_no_locks mode)) in
            let ins = zero_ins Hott.dim in
            (* Compute terms that project each fibrancy field out of the codatatype and apply it to the index-zero variable 'x'. *)
            let idm = Modality.id mode in
            let idf = Modality.filter_id mode Hott.dim in
            let onx :
                Hott.dim Field.t -> (mode, (hb, (mode id, D.zero) dim_entry) snoc, kinetic) term =
             fun trlift ->
              app
                (Field
                   ( Kinetic,
                     modal_id mode (weaken mode (Shift (Hott.dim, f.plusmap, f.ty))),
                     trlift,
                     ins ))
                idm (plus_no_lock mode) x in
            let trr_x, liftr_x, trl_x, liftl_x = (onx ftrr, onx fliftr, onx ftrl, onx fliftl) in
            (* xrcube and xlcube are 1-dimensional cubes consisting of the index-zero variable 'x' and its transports right or left. *)
            match (Hott.cube x trr_x liftr_x, Hott.cube trl_x x liftl_x) with
            | Some xrcube, Some xlcube ->
                (* This generic functions computes the specified field projection 'fld' of any of the fibrancy fields, by applying that fibrancy field to the corresponding 'fld' of the input. *)
                let trlift : type m.
                    Hott.dim Field.t ->
                    ( Hott.dim,
                      (mode, (hb, (mode id, D.zero) dim_entry) snoc, kinetic) term )
                    CubeOf.t ->
                    (mode * (m * (hb, (mode id, D.zero) dim_entry) snoc * potential * et))
                    StructfieldAbwd.entry =
                 fun trlift xcube ->
                  let sty =
                    Shift
                      ( Hott.dim,
                        f.plusmap,
                        Lam
                          ( singleton_variables f.glue (`Anon no_hints),
                            f.glue,
                            Modality.filter_id mode f.glue,
                            fld_ty ) ) in
                  StructfieldAbwd.Entry
                    ( fld,
                      Lower
                        ( Modalcell.id_adjunction mode,
                          plus_no_lock mode,
                          Realize
                            (app
                               (Field
                                  ( Kinetic,
                                    modal_id mode
                                      (App
                                         ( Kinetic,
                                           weaken mode sty,
                                           Hott.dim,
                                           idf,
                                           Modal (idm, plus_no_lock mode, xcube) )),
                                    trlift,
                                    ins ))
                               idm (plus_no_lock mode)
                               (Field (Kinetic, modal_id mode x, fld, ins_zero f.dim))),
                          `Labeled ) )
                 (* TODO: Once it's written, call this from Check.check_codata too. *)
                 (* Entry (f, Higher _) *) in
                let new_trr, new_liftr, new_trl, new_liftl =
                  ( trlift ftrr xrcube,
                    trlift fliftr xrcube,
                    trlift ftrl xlcube,
                    trlift fliftl xlcube ) in
                Fibrancy
                  {
                    f with
                    trr = Snoc (f.trr, new_trr);
                    liftr = Snoc (f.liftr, new_liftr);
                    trl = Snoc (f.trl, new_trl);
                    liftl = Snoc (f.liftl, new_liftl);
                  }
            | _ -> Fibrancy f))

  (* After all the codatafields have been added, we can "finish" the job at the time of evaluation, combining the StructfieldAbwds for the four user fibrancy fields, and a computation of the corecursive field id, to produce a single StructfieldAbwd whose fields are the five fibrancy fields. *)
  let rec finish : type mode g n nh b hb et.
      mode Mode.t ->
      (mode * b * D.zero * g * et) CodatafieldAbwd.t ->
      (mode, D.zero, g, n, nh, b, hb, et) codata_fibrancy ->
      (mode * (g * b * potential * no_eta)) StructfieldAbwd.t =
   fun mode fields
       { evaldim = Eq; glue; dim; length; plusmap; ty; eta; dimh; trr; trl; liftr; liftl } ->
    let idm = Modality.id mode in
    let xname = singleton_variables D.zero (`Named "x") in
    let plusfam x = Some (PlusFam.PlusFam (plusmap, x)) in
    let _pluszero x = Some (PlusFam.PlusFam (Plusmap.zerol length, x)) in
    (* Generic function combining trr and trl. *)
    let tr : type r.
        [ `Left | `Right ] ->
        (mode * (n * (hb, (mode id, D.zero) dim_entry) snoc * potential * et)) StructfieldAbwd.t ->
        (g, Hott.dim, r) pbij ->
        (r, mode * b) PlusFam.t =
     fun _which fields p ->
      match singleton_pbij p Hott.singleton with
      (* This is the "tr.e" case when we just pass off to the type of the field. *)
      | Left ->
          plusfam
            (Lam
               ( xname,
                 D.zero,
                 Modality.filter_id mode D.zero,
                 Struct { dim; eta; energy = Potential; fields } ))
      (* This is the tr.1/tr.2 case when we should use the 1-1 correspondence data supplied.  The insertion is an insertion into g, the glue dimension.  Currently we don't do anything here, however, because the only case when this could happen is for a glue type, and we deal with those specially by bootstrapping their fibrancy and insesrting it using the is_glue marker.  *)
      | Right _ins -> None in
    let trr = PlusPbijmap.build glue Hott.dim { build = (fun p -> tr `Right trr p) } in
    let trl = PlusPbijmap.build glue Hott.dim { build = (fun p -> tr `Left trl p) } in
    let dimh = D.plus_out Hott.dim dimh in
    (* Generic function combining liftr and liftl. *)
    let lift : type r.
        [ `Left | `Right ] ->
        (mode * (nh * (hb, (mode id, D.zero) dim_entry) snoc * potential * et)) StructfieldAbwd.t ->
        (g, Hott.dim, r) pbij ->
        (r, mode * b) PlusFam.t =
     fun _which fields p ->
      match singleton_pbij p Hott.singleton with
      | Left ->
          plusfam
            (Lam
               ( xname,
                 D.zero,
                 Modality.filter_id mode D.zero,
                 Struct { dim = dimh; eta; energy = Potential; fields } ))
      | Right _ins -> None in
    let liftr = PlusPbijmap.build glue Hott.dim { build = (fun p -> lift `Right liftr p) } in
    let liftl = PlusPbijmap.build glue Hott.dim { build = (fun p -> lift `Left liftl p) } in
    (* The 'id' field of a direction, whose dimension is the singleton k of arity l. *)
    let id_entry : type k l.
        k is_singleton ->
        (k, l) singleton_len ->
        k Field.t ->
        (mode * (g * b * potential * no_eta)) StructfieldAbwd.entry =
     fun one sl fld ->
      let k = Field.dim fld in
      let (Exists (type kb) (kplusmap : (k, b, kb, mode) plusmap)) = plusmap_exists k length in
      let id : type r. (g, k, r) pbij -> (r, mode * b) PlusFam.t =
       fun p ->
        match singleton_pbij p one with
        | Left -> (
            match D.compare_zero glue with
            | Zero ->
                let (Zero_vars_of_len (type c) ((z, xs) : (mode, kb, c) zero_vars * _)) =
                  zero_vars_of_len mode (singleton_len_out sl) in
                let klength = Plusmap.cod k kplusmap in
                let clength = tctx_vars mode klength z in
                let tube_of xs =
                  TubeOf.of_cube_bwv D.zero sl (D.zero_plus k) (Bwv.map CubeOf.singleton xs) in
                (* The fields of the instantiated codatatype are in the context extended by its self variable, in which the boundary variables are weakened once more and the self variable fills the cube. *)
                let xtube = tube_of (Bwv.map (weaken mode) xs) in
                let xcube = TubeOf.plus_cube xtube (CubeOf.singleton (var_now mode)) in
                let idf = Modality.filter_id mode k in
                (* The instantiated codatatype is the degeneration of the n-dimensional one by k, which is on the left of its dimension (see Act.deg_plus_to). *)
                let (Plus (type nk) (dimk : (k, n, nk) D.plus)) = D.plus dim in
                let folder :
                    (mode * c * D.zero * g * et) CodatafieldAbwd.t * (mode, g, nk, c, et) t ->
                    (mode * b * D.zero * g * et) CodatafieldAbwd.entry ->
                    (mode * c * D.zero * g * et) CodatafieldAbwd.t * (mode, g, nk, c, et) t =
                 fun (fields, fib)
                     (CodatafieldAbwd.Entry (fld, Codatafield (selfvar, adj, plus_lock, fldty))) ->
                  match fldty with
                  | Lower fldty -> (
                      match Modalcell.compare_adjunction_id adj with
                      | Neq ->
                          (* MODALTODO: fibrancy of modal fields *)
                          (fields, fib)
                      | Eq ->
                          let Eq = plus_lock_id plus_lock in
                          let xsname = singleton_variables D.zero (`Named "x") in
                          let field =
                            CodatafieldAbwd.Entry
                              ( fld,
                                Codatafield
                                  ( selfvar,
                                    Modalcell.id_adjunction mode,
                                    plus_no_lock mode,
                                    Lower
                                      (Inst
                                         ( Kinetic,
                                           App
                                             ( Kinetic,
                                               weaken mode
                                                 (weaken_vars mode z
                                                    (Shift
                                                       ( k,
                                                         kplusmap,
                                                         Lam
                                                           ( xsname,
                                                             D.zero,
                                                             Modality.filter_id mode D.zero,
                                                             fldty ) ))),
                                               k,
                                               idf,
                                               Modal (idm, plus_no_lock mode, xcube) ),
                                           (* The boundary variables are elements of the dim-dimensional codatatype, so their fields are projected at dimension dim (which is nonzero when id is iterated). *)
                                           TubeOf.mmap
                                             {
                                               map =
                                                 (fun _ [ x ] -> field mode x fld (ins_zero dim));
                                             }
                                             [ xtube ] )) ) ) in
                          (Snoc (fields, field), add_field mode fib field))
                  | Higher _ ->
                      (* TODO *)
                      (fields, fib) in
                let fields, Fibrancy fib =
                  Bwd.fold_left folder
                    ( Emp,
                      empty glue (D.plus_out k dimk) clength eta
                        (Inst (Kinetic, weaken_vars mode z (Shift (k, kplusmap, ty)), tube_of xs))
                    )
                    fields in
                let fib = finish mode fields fib in
                Some
                  (PlusFam.PlusFam
                     ( kplusmap,
                       id_lams mode z
                         (Struct { dim = glue; eta = Noeta; energy = Potential; fields = fib }) ))
            | Pos _ ->
                (* The corecursive case for 1-1 correspondences.  Again, this would be only for glue, so we ignore it. *)
                None)
        | Right _ins ->
            (* Would also be only for glue. *)
            None in
      StructfieldAbwd.Entry
        ( fld,
          LazyHigher
            ( Modalcell.id_adjunction mode,
              plus_no_lock mode,
              lazy (PlusPbijmap.build glue k { build = (fun p -> id p) }) ) ) in
    (* Fibrancy fields are always non-modal, i.e. over the identity adjunction. *)
    let idadj = Modalcell.id_adjunction mode in
    let idlock = plus_no_lock mode in
    Emp
    <: StructfieldAbwd.Entry (ftrr, Higher (idadj, idlock, trr))
    <: Entry (fliftr, Higher (idadj, idlock, liftr))
    <: Entry (ftrl, Higher (idadj, idlock, trl))
    <: Entry (fliftl, Higher (idadj, idlock, liftl))
    |> fun flds ->
    (* A mode that is discrete for a direction has no 'id' field for it, as its types have no instantiations in that direction. *)
    List.fold_left
      (fun flds (Id_field (one, fld)) ->
        if Mode.allows_dims mode (Field.dim fld) then
          let (Has_singleton_len sl) = singleton_len one in
          Snoc (flds, id_entry one sl fld)
        else flds)
      flds !id_fields

  (* TODO: It would be nice to memoize the "finish" computation.  But we can't store it as a mutable field inside a Term, because it contains a LazyHigher and so is not marshalable.  Maybe we could use a hashtable, but it would be tricky to ensure the output types depend correctly on the input ones.  I guess we could have a mutable Map depending on 'n' and 'a' and then hashtables inside of that.  But then it starts to get questionable how much time would be saved.  Let's wait until we do some profiling and see if this is actually a pain point. *)
  let finished : type mode n nh a ha et.
      mode Mode.t ->
      (mode * a * D.zero * n * et) CodatafieldAbwd.t ->
      (mode, D.zero, n, n, nh, a, ha, et) codata_fibrancy ->
      (mode, n, a, et) is_glue option ->
      (mode * (n * a * potential * no_eta)) StructfieldAbwd.t =
   fun mode fields fibrancy is_glue ->
    (* Fibrancy of glue-types is bootstrapped later and saved to the ref above, so here we detect whether the type is glue and insert that value if so. *)
    match is_glue with
    | Some Glue -> (
        match GlueValuesMap.find_opt mode !glue with
        | None -> Emp
        | Some fields -> fields)
    | None -> finish mode fields fibrancy
end

let universe : type mode.
    mode Mode.t -> (mode * (D.zero * mode emp * potential * no_eta)) StructfieldAbwd.t option Lazy.t
    =
 fun _mode -> Lazy.from_val None

let data : unit option Lazy.t = Lazy.from_val None
