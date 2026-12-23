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

(* The corecursive fibrancy fields, one for each direction: the field of a direction gives the fibrancy of the instantiations of a type in that direction.  The transport and lifting fields are only in the direction of higher observational type theory, but fibrancy is preserved by instantiation in every direction.  These are read off from the definition of isFibrant when it is bootstrapped: they are its higher fields other than the four above, each of which has the dimension of a single direction. *)
type id_field = Id_field : 'k is_singleton * 'k Field.t -> id_field

let id_fields : id_field list ref = ref []

(* Whether the bootstrap defining these fields has been installed.  In a run of Narya it always is, but applications that don't supply a bootstrap, such as jsNarya and some white-box tests, have no fibrancy fields. *)
let installed () = not (List.is_empty !id_fields)

(* The 'id' field whose dimension is the given one, which must be a single direction.  Once the bootstrap is installed, every direction has one. *)
let id_field : type k. k D.t -> k Field.t =
 fun k ->
  match
    List.find_map
      (fun (Id_field (_, f)) : k Field.t option ->
        match D.compare (Field.dim f) k with
        | Eq -> Some f
        | Neq -> None)
      !id_fields
  with
  | Some f -> f
  | None -> Reporter.fatal (Anomaly "direction has no fibrancy id field")

(* Whether a field of isFibrant is one of the 'id' fields. *)
let is_id_field : type i. i Field.t -> bool =
 fun f ->
  List.exists
    (fun (Id_field (_, f')) ->
      match Field.equal f f' with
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

(* The context extension by such variables, as used for weakening. *)
let rec plus_with_vars : type mode b c.
    mode Mode.t -> (mode, b, c) zero_vars -> (b, mode, mode id, mode, c) plus_with_locks =
 fun mode z ->
  match z with
  | Zero_vars -> plus_with_no_locks mode
  | Suc_vars z -> plus_with_locks_dim (plus_with_vars mode z) D.zero (Modality.id mode)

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

  (* The fibrancy computation needs only the type of each field, not the rest of a Codatafield.  This is lucky, since in 'finish' below we also have to construct the fields of the instantiations of a codatatype, and there we don't have the termctx that a higher codatafield also records.

     The type of a lower field is in the context b locked by the right adjoint of the field's adjunction, giving bg, and then extended by the self variable, which is annotated by the left adjoint f and has the glue dimension g.  The elements of the codatatype have dimension n, which is larger than g for an instantiation of a higher-dimensional version of it.  Thus a higher field, of dimension i, has one instance for each partial bijection from n to i, whose type lives in the context of the self variable degenerated by its remaining dimensions.  For a codatatype as declared, there is only one.  (A codatatype with higher fields can't be glue-like, so g is then zero.) *)
  type (_, _, _, _, _, _, _) field =
    | Fib_lower :
        ('gmode, ('bg, ('f, 'g) dim_entry) snoc, kinetic) term
        -> (D.zero, 'gmode, 'f, 'bg, 'g, 'n, 'et) field
    | Fib_higher :
        ('n, 'i, 'gmode * ('bg, ('f, D.zero) dim_entry) snoc) FieldtypePbijmap.t
        -> ('i, 'gmode, 'f, 'bg, D.zero, 'n, no_eta) field

  type (_, _, _, _, _) entry =
    | Entry :
        'i Field.t
        * ('mode, 'f, 'right, 'gmode) Modalcell.adjunction
        * ('b, 'mode, 'right, 'gmode, 'bg) plus_lock
        * ('i, 'gmode, 'f, 'bg, 'g, 'n, 'et) field
        -> ('mode, 'b, 'g, 'n, 'et) entry

  let of_codatafield : type mode b n et.
      (mode * b * D.zero * n * et) CodatafieldAbwd.entry -> (mode, b, n, n, et) entry =
   fun (Entry (fld, Codatafield (_, adj, plus_lock, fldty))) ->
    match fldty with
    | Lower ty -> Entry (fld, adj, plus_lock, Fib_lower ty)
    | Higher (_, tys) -> Entry (fld, adj, plus_lock, Fib_higher tys)

  (* The filter by a modality at a dimension, if it is trivial.  If the left adjoint of a modal field filters a dimension nontrivially, the field doesn't exist at that dimension. *)
  let unfiltered : type dom f mode k.
      (dom, f, mode) Modality.t -> k D.t -> (dom, f, mode, k, k) Modality.filter_dim option =
   fun f k ->
    let (Has_filter filter) = Modality.filter f k in
    match Modality.filter_is_trivial k filter with
    | Some Eq -> Some filter
    | None -> None

  (* An element of the codatatype, in a context a, has to be transported along the unit of a field's adjunction to be used behind locks by both adjoints, such as to project that field from it in a context that is already locked by the right adjoint.  For a non-modal field with no intervening variables, this does nothing. *)
  let key_unit : type mode f right gmode a ag agf s.
      (mode, f, right, gmode) Modalcell.adjunction ->
      (a, mode, right, gmode, ag) plus_with_locks ->
      (ag, gmode, f, mode, agf) plus_lock ->
      (mode, a, s) term ->
      (mode, agf, s) term =
   fun (Adjunction { left; right_left; unit; _ }) glock flock tm ->
    let mode = Modality.src left in
    match plus_with_locks_comp glock (plus_with_locks_of_plus_lock flock) right_left with
    | Plus_with_locks (Zero, Zero _) -> tm
    | plus_tgt -> Key { tm; cell = unit; plus_src = plus_no_lock mode; plus_tgt }

  (* The type of a lower field in the k-dimensional version of the codatatype, which is a k-dimensional type.  We are given:
     - The degeneration kbg by k of the locked context bg of the field's type, and a way to weaken it to the (also locked) context a where we are working.
     - A k-dimensional cube of elements, behind a further lock by the left adjoint f, whose top element belongs to the k-dimensional version of the codatatype. *)
  let lower_type : type mode f gmode k bg kbg a af g.
      (mode, f, gmode) Modality.t ->
      (mode, f, gmode, k, k) Modality.filter_dim ->
      g D.t ->
      (mode, f, gmode, g, g) Modality.filter_dim ->
      (k, bg, kbg, gmode) plusmap ->
      ((gmode, kbg, kinetic) term -> (gmode, a, kinetic) term) ->
      (a, gmode, f, mode, af) plus_lock ->
      (k, (mode, af, kinetic) term) CubeOf.t ->
      (gmode, (bg, (f, g) dim_entry) snoc, kinetic) term ->
      (gmode, a, kinetic) term =
   fun left filter glue gfilter kplusmap wk flock xcube fldty ->
    let k = CubeOf.dim xcube in
    let fam = Lam (singleton_variables glue (`Anon no_hints), glue, gfilter, fldty) in
    App (Kinetic, wk (Shift (k, kplusmap, fam)), k, filter, Modal (left, flock, xcube))

  (* Similarly, given an instance of a higher field with remaining dimensions r2, whose type is thus a family over r2-cubes of elements, we compute the type of an instance of the corresponding field in the k-dimensional version of the codatatype.  In addition to the above data, we are given a partial bijection from k to r2, telling which dimensions of k are matched with the field.  Those that aren't, s, are added to the dimension of the type, so the result is an s-dimensional type that the caller must instantiate if s is nonzero.  The dimensions r of r2 that aren't matched remain, so the result lives in the context ra obtained by degenerating a by them.  The elements of the codatatype have dimension n, so the faces of dimension l of the cube have dimension l+n. *)
  let instance_type : type mode f gmode k bg kbg a af r r2 ra n.
      (mode, f, gmode) Modality.t ->
      n D.t ->
      (k, bg, kbg, gmode) plusmap ->
      ((gmode, kbg, kinetic) term -> (gmode, a, kinetic) term) ->
      (a, gmode, f, mode, af) plus_lock ->
      (k, (mode, af, kinetic) term) CubeOf.t ->
      (k, r2, r) pbij ->
      (r, a, ra, gmode) plusmap ->
      (r2, gmode * (bg, (f, D.zero) dim_entry) snoc) FieldtypeFam.t ->
      (gmode, ra, kinetic) term =
   fun left n kplusmap wk flock xcube (Pbij (ins, shuf)) pm (Fieldtype (ic0, fldty)) ->
    let k = dom_ins ins in
    let r = left_shuffle shuf in
    let r2 = out_shuffle shuf in
    (* We separate the degeneration of bg from the self variable, which becomes an r2-cube. *)
    let (Suc (ic0_b, Inject (Plus_dim (q_zero, _, r2filter)), Suc (Zero, Dim _))) = ic0 in
    let q = Modality.filtered r2 r2filter in
    let Eq = D.plus_uniq q_zero (D.plus_zero q) in
    let (Plus rk) = D.plus k in
    let (Plus sr2) = D.plus r2 in
    let deg = deg_of_pbij_plus ins shuf rk sr2 in
    (* When this is evaluated at dimension m, the parameters bg have dimension m+r+k, whereas the family needs an environment of dimension m+s+r2.  So we strip off r and k from the context (the Shifts), permute them in the evaluation dimension (the Unact), and restore r2 to the context (the Unshift).  The result is a function on (s+r2)-cubes. *)
    let fam =
      Shift
        ( r,
          pm,
          wk
            (Shift
               ( k,
                 kplusmap,
                 Unact
                   ( op_of_deg deg,
                     Unshift
                       (r2, ic0_b, Lam (singleton_variables q (`Anon no_hints), r2, r2filter, fldty))
                   ) )) ) in
    (* The elements likewise get degenerated by r, behind the lock, and permuted. *)
    let (Shift (fpm, rflock)) = shift_unplus_lock r pm flock in
    let sr2_dim = D.plus_out (cod_left_ins ins) sr2 in
    let args =
      CubeOf.build sr2_dim
        {
          build =
            (fun fa ->
              let (Op (frk, p)) = deg_sface deg fa in
              let (SFace_of_plus (_, fr, fk)) = sface_of_plus rk frk in
              let x = Shift (r, fpm, Unact (op_of_sface fr, CubeOf.find xcube fk)) in
              let (Plus cod_n) = D.plus n in
              let (Plus dom_n) = D.plus n in
              Act (Kinetic, x, deg_plus p cod_n dom_n, other));
        } in
    match unfiltered left sr2_dim with
    | None -> Reporter.fatal (Anomaly "filtered dimension of higher modal field in fibrancy")
    | Some filter -> App (Kinetic, fam, sr2_dim, filter, Modal (left, rflock, args))

  (* An instance of a higher field of an element of dimension n, in its context degenerated by the remaining dimensions.  We use those extra dimensions to make the partial bijection into an insertion. *)
  let instance : type mode f gmode a af ra i n r.
      (mode, f, gmode) Modality.t ->
      (a, gmode, f, mode, af) plus_lock ->
      (r, a, ra, gmode) plusmap ->
      (mode, af, kinetic) term ->
      i Field.t ->
      (n, i, r) pbij ->
      (gmode, ra, kinetic) term =
   fun left flock pm x fld (Pbij (ins, shuf)) ->
    let r = left_shuffle shuf in
    let (Plus r_n) = D.plus (dom_ins ins) in
    let (Shift (fpm, rflock)) = shift_unplus_lock r pm flock in
    Field (Kinetic, Modal (left, rflock, Shift (r, fpm, x)), fld, ins_plus_of_pbij ins shuf r_n)

  (* A way to regard the instances of a field of dimension i for elements of dimension s as instances for elements of dimension n. *)
  type ('n, 'i, 's) unmatched = { unmatched : 'r. ('s, 'i, 'r) pbij -> ('n, 'i, 'r) pbij }

  let unmatched_hott : type n nh i r. (Hott.dim, n, nh) D.plus -> (nh, i, r) pbij -> (n, i, r) pbij
      =
   fun hn p ->
    let (Pbij_of_plus (p, Pbij (ins, shuf))) = pbij_of_plus hn p in
    match D.compare_zero (cod_right_ins ins) with
    | Zero ->
        let Eq = eq_of_shuffle_zero shuf in
        p
    | Pos _ -> Reporter.fatal (Anomaly "fibrancy of a higher field in the direction of HOTT")

  (* Given a field, add the corresponding behavior of the fibrancy fields. *)
  let add_fibfield : type mode g n b et.
      mode Mode.t -> (mode, g, n, b, et) t -> (mode, b, g, n, et) entry -> (mode, g, n, b, et) t =
   fun mode (Fibrancy (type nh hb) (fib : (mode, D.zero, g, n, nh, b, hb, et) codata_fibrancy))
       (Entry
          (type i f right gmode bg)
          ((fld, adj, block, fldty) :
            i Field.t
            * (mode, f, right, gmode) Modalcell.adjunction
            * (b, mode, right, gmode, bg) plus_lock
            * (i, gmode, f, bg, g, n, et) field)) ->
    let (Adjunction { left; right; _ }) = adj in
    let gmode = Modality.tgt left in
    let idm = Modality.id mode in
    let ins = zero_ins Hott.dim in
    (* x is the index-zero variable. *)
    let x = var_now mode in
    (* Compute terms that project each fibrancy field out of the codatatype and apply it to the index-zero variable 'x'. *)
    let onx : Hott.dim Field.t -> (mode, (hb, (mode id, D.zero) dim_entry) snoc, kinetic) term =
     fun trlift ->
      app
        (Field
           ( Kinetic,
             modal_id mode (weaken mode (Shift (Hott.dim, fib.plusmap, fib.ty))),
             trlift,
             ins ))
        idm (plus_no_lock mode) x in
    (* Each component of the output lives in that context locked by the right adjoint, and in it we use elements of the codatatype behind a further lock by the left adjoint. *)
    let (Has_plus_lock (type xg) (glock : (_, mode, right, gmode, xg) plus_lock)) =
      plus_lock right in
    let (Has_plus_lock (type xgf) (flock : (xg, gmode, f, mode, xgf) plus_lock)) = plus_lock left in
    let keyed tm = key_unit adj (plus_with_locks_of_plus_lock glock) flock tm in
    let x, trr_x, liftr_x, trl_x, liftl_x =
      (keyed x, keyed (onx ftrr), keyed (onx fliftr), keyed (onx ftrl), keyed (onx fliftl)) in
    (* The type of the field is degenerated behind the lock, and then weakened by x. *)
    let (Shift (eplusmap, hblock)) = shift_unplus_lock Hott.dim fib.plusmap block in
    let wk tm = weaken_gen hblock tm (plus_with_locks_of_dim_plus_lock D.zero idm glock) in
    (* xrcube and xlcube are 1-dimensional cubes consisting of 'x' and its transports right or left. *)
    match
      ( Hott.cube x trr_x liftr_x,
        Hott.cube trl_x x liftl_x,
        unfiltered left Hott.dim,
        unfiltered left fib.glue )
    with
    | Some _, Some _, None, _ -> Reporter.fatal (Anomaly "modality filters the direction of HOTT")
    (* A field whose modality filters the glue dimension isn't allowed, but in that case the typechecker reports an error and goes on with a failed field, which we omit. *)
    | Some xrcube, Some xlcube, Some filter, Some gfilter -> (
        (* The specified field of any of the fibrancy fields is computed by applying that fibrancy field, in an e-dimensional version of the type of the field, to the corresponding field of the input. *)
        let apply : type a.
            Hott.dim Field.t ->
            (gmode, a, kinetic) term ->
            (gmode, a, kinetic) term ->
            (gmode, a, potential) term =
         fun trlift ty x_fld ->
          Realize
            (app
               (Field (Kinetic, modal_id gmode ty, trlift, ins))
               (Modality.id gmode) (plus_no_lock gmode) x_fld) in
        match fldty with
        | Fib_lower fldty ->
            let trlift : type s.
                Hott.dim Field.t ->
                (Hott.dim, (mode, xgf, kinetic) term) CubeOf.t ->
                (mode * (s * (hb, (mode id, D.zero) dim_entry) snoc * potential * et))
                StructfieldAbwd.entry =
             fun trlift xcube ->
              let ty = lower_type left filter fib.glue gfilter eplusmap wk flock xcube fldty in
              let x_fld = Field (Kinetic, Modal (left, flock, x), fld, ins_zero fib.dim) in
              StructfieldAbwd.Entry (fld, Lower (adj, glock, apply trlift ty x_fld, `Labeled)) in
            Fibrancy
              {
                fib with
                trr = Snoc (fib.trr, trlift ftrr xrcube);
                liftr = Snoc (fib.liftr, trlift fliftr xrcube);
                trl = Snoc (fib.trl, trlift ftrl xlcube);
                liftl = Snoc (fib.liftl, trlift fliftl xlcube);
              }
        | Fib_higher tys ->
            let xglength =
              lock_tctx
                (Plusmap.Dom.suc (Plusmap.cod Hott.dim fib.plusmap) (Dim (D.zero, idm)))
                glock in
            (* A higher field can't involve the direction e of HOTT (issue #258), so none of its instances are matched with the direction of transport.  Thus the instances for transport and for lifting are the same as those of the elements, and each is given by transport or lifting in the e-dimensional version of its type. *)
            let trlift : type s.
                s D.t ->
                (n, i, s) unmatched ->
                Hott.dim Field.t ->
                (Hott.dim, (mode, xgf, kinetic) term) CubeOf.t ->
                (mode * (s * (hb, (mode id, D.zero) dim_entry) snoc * potential * no_eta))
                StructfieldAbwd.entry =
             fun s { unmatched } trlift xcube ->
              let build : type r. (s, i, r) pbij -> (r, gmode * xg) PlusFam.t =
               fun p ->
                let p = unmatched p in
                let r = remaining p in
                let (Exists pm) = plusmap_exists r xglength in
                let ty =
                  instance_type left fib.dim eplusmap wk flock xcube
                    (Pbij (ins_zero Hott.dim, shuffle_zero r))
                    pm (FieldtypePbijmap.find p tys) in
                Some (PlusFam (pm, apply trlift ty (instance left flock pm x fld p))) in
              StructfieldAbwd.Entry
                (fld, Higher (adj, glock, PlusPbijmap.build s (Field.dim fld) { build })) in
            let tr = { unmatched = (fun p -> p) } in
            let lift = { unmatched = (fun p -> unmatched_hott fib.dimh p) } in
            let nh = D.plus_out Hott.dim fib.dimh in
            Fibrancy
              {
                fib with
                trr = Snoc (fib.trr, trlift fib.dim tr ftrr xrcube);
                liftr = Snoc (fib.liftr, trlift nh lift fliftr xrcube);
                trl = Snoc (fib.trl, trlift fib.dim tr ftrl xlcube);
                liftl = Snoc (fib.liftl, trlift nh lift fliftl xlcube);
              })
    | _ -> Fibrancy fib

  (* Given the typechecked version of a field, add the corresponding behavior of the fibrancy fields. *)
  let add_field : type mode n b et.
      mode Mode.t ->
      (mode, n, n, b, et) t ->
      (mode * b * D.zero * n * et) CodatafieldAbwd.entry ->
      (mode, n, n, b, et) t =
   fun mode fib entry -> add_fibfield mode fib (of_codatafield entry)

  (* After all the fields have been added, we can "finish" the job at the time of evaluation, combining the StructfieldAbwds for the four user fibrancy fields, and a computation of the corecursive field id, to produce a single StructfieldAbwd whose fields are the five fibrancy fields. *)
  let rec finish_fields : type mode g n nh b hb et.
      mode Mode.t ->
      (mode, b, g, n, et) entry Bwd.t ->
      (mode, D.zero, g, n, nh, b, hb, et) codata_fibrancy ->
      (mode * (g * b * potential * no_eta)) StructfieldAbwd.t =
   fun mode fields
       { evaldim = Eq; glue; dim; length; plusmap; ty; eta; dimh; trr; trl; liftr; liftl } ->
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
                (* The instantiated codatatype is the degeneration of the n-dimensional one by k, which is on the left of its dimension (see Act.deg_plus_to). *)
                let (Plus (type nk) (dimk : (k, n, nk) D.plus)) = D.plus dim in
                let nk = D.plus_out k dimk in
                let folder :
                    (mode, c, g, nk, et) entry Bwd.t * (mode, g, nk, c, et) t ->
                    (mode, b, g, n, et) entry ->
                    (mode, c, g, nk, et) entry Bwd.t * (mode, g, nk, c, et) t =
                 fun (fields, fib)
                     (Entry
                        (type i f right gmode bg)
                        ((fld, adj, block, fldty) :
                          i Field.t
                          * (mode, f, right, gmode) Modalcell.adjunction
                          * (b, mode, right, gmode, bg) plus_lock
                          * (i, gmode, f, bg, g, n, et) field)) ->
                  let (Adjunction { left; right; _ }) = adj in
                  match (unfiltered left k, unfiltered left glue) with
                  (* A modal field whose modality is discrete in direction k doesn't exist in the instantiated codatatype.  (And one that is discrete in the glue dimension is a failed one, as in add_fibfield.) *)
                  | None, _ | _, None -> (fields, fib)
                  | Some filter, Some gfilter ->
                      (* The fields of the instantiated codatatype are in its context locked by the right adjoint, giving cg, and then extended by its self variable.  In that context, the cube of elements that they depend on, which are behind a further lock by the left adjoint, consists of the boundary variables and the self variable. *)
                      let (Has_plus_lock (type cg) (clock : (c, mode, right, gmode, cg) plus_lock))
                          =
                        plus_lock right in
                      let (Has_plus_lock
                             (type cxf)
                             (flock :
                               ((cg, (f, D.zero) dim_entry) snoc, gmode, f, mode, cxf) plus_lock)) =
                        plus_lock left in
                      let cxlock =
                        plus_with_locks_dim (plus_with_locks_of_plus_lock clock) D.zero left in
                      let ends = Bwv.map (key_unit adj cxlock flock) xs in
                      let self =
                        Var (Index (Now, id_sface D.zero, left, plus_with_locks_of_plus_lock flock))
                      in
                      let xcube = TubeOf.plus_cube (tube_of ends) (CubeOf.singleton self) in
                      let (Shift (kbgplusmap, kblock)) = shift_unplus_lock k kplusmap block in
                      let wk tm =
                        weaken_gen kblock tm
                          (plus_with_locks_comp (plus_with_vars mode z) cxlock
                             (Modality.id_comp right)) in
                      let fldty : (i, gmode, f, cg, g, nk, et) field =
                        match fldty with
                        | Fib_lower fldty ->
                            (* The boundary variables are elements of the dim-dimensional codatatype, so their fields are projected at dimension dim (which is nonzero when id is iterated). *)
                            let ends =
                              Bwv.map
                                (fun x ->
                                  Field (Kinetic, Modal (left, flock, x), fld, ins_zero dim))
                                ends in
                            Fib_lower
                              (Inst
                                 ( Kinetic,
                                   lower_type left filter glue gfilter kbgplusmap wk flock xcube
                                     fldty,
                                   tube_of ends ))
                        | Fib_higher tys ->
                            let cxlength =
                              Plusmap.Dom.suc (lock_tctx clength clock) (Dim (D.zero, left)) in
                            let build : type r.
                                (nk, i, r) pbij ->
                                (r, gmode * (cg, (f, D.zero) dim_entry) snoc) FieldtypeFam.t =
                             fun p ->
                              (* An instance for the elements of the instantiated codatatype consists of an instance for the elements of the original one, along with whether k is matched with one of its remaining dimensions. *)
                              let (Pbij_of_plus (p, kp)) = pbij_of_plus dimk p in
                              let (Exists pm) = plusmap_exists (remaining kp) cxlength in
                              let ty =
                                instance_type left dim kbgplusmap wk flock xcube kp pm
                                  (FieldtypePbijmap.find p tys) in
                              let (Pbij (kins, shuf)) = kp in
                              match D.compare_zero (cod_right_ins kins) with
                              | Zero ->
                                  (* If not, then as for a lower field the type is k-dimensional, and has to be instantiated at that instance of the fields of the boundary variables. *)
                                  let Eq = eq_of_shuffle_zero shuf in
                                  let ends =
                                    Bwv.map (fun x -> instance left flock pm x fld p) ends in
                                  Fieldtype (pm, Inst (Kinetic, ty, tube_of ends))
                              | Pos _ ->
                                  (* If it is, then the boundary variables have been incorporated in the cube that the type depends on. *)
                                  Fieldtype (pm, ty) in
                            Fib_higher (FieldtypePbijmap.build nk (Field.dim fld) { build }) in
                      let field = Entry (fld, adj, clock, fldty) in
                      (Snoc (fields, field), add_fibfield mode fib field) in
                let fields, Fibrancy fib =
                  Bwd.fold_left folder
                    ( Emp,
                      empty glue nk clength eta
                        (Inst (Kinetic, weaken_vars mode z (Shift (k, kplusmap, ty)), tube_of xs))
                    )
                    fields in
                let fib = finish_fields mode fields fib in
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

  let finish : type mode n nh b hb et.
      mode Mode.t ->
      (mode * b * D.zero * n * et) CodatafieldAbwd.t ->
      (mode, D.zero, n, n, nh, b, hb, et) codata_fibrancy ->
      (mode * (n * b * potential * no_eta)) StructfieldAbwd.t =
   fun mode fields fibrancy ->
    let fields = Bwd.map of_codatafield fields in
    finish_fields mode fields fibrancy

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
