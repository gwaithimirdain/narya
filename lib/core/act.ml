open Util
open Perhaps
open Dim
open Modal
open Tctx
open Reporter
open Term
open Value
open Env
open View

(* Operator actions on values.  Unlike substitution, operator actions take a *value* as input (and produces another value). *)

(* A stuck spine with its final instantiation, if any, split off. *)
type (_, _) stuck_split_inst =
  | No_inst : ('hmode, 'mode, noninst) stuck_spine -> ('hmode, 'mode) stuck_split_inst
  | Has_inst :
      ('hmode, 'mode, noninst) stuck_spine * 'k D.pos * ('n, 'k, 'nk, 'mode normal) TubeOf.t
      -> ('hmode, 'mode) stuck_split_inst

(* Since values don't have a statically specified dimension, we have to act on them by an *arbitrary* degeneracy, which means that in many places we have to check dynamically that the dimensions either match or can be extended to match.  This function encapsulates that. *)
let deg_plus_to : type m n nk. on:string -> ?err:dim_err -> (m, n) deg -> nk D.t -> nk deg_of =
 fun ~on ?err s nk ->
  match D.factor nk (cod_deg s) with
  | None -> (
      match err with
      | Some err -> fatal (err.make ~needed:(cod_deg s) ~got:nk)
      | None -> fatal (Invalid_degeneracy_action (on, nk, cod_deg s)))
  | Some (Factor nk) ->
      let (Plus mk) = D.plus (D.plus_right nk) in
      let sk = deg_plus s nk mk in
      Of sk

(* Degenerate and shift the stored environment of a higher structfield so that one of its stored terms can be evaluated in it.  The data comes from decomposing a partial bijection on the field's evaluation dimension through 'plusdim' (unplus_pbij): 'rr' shuffles the remaining dimensions 'r3 of the outer decomposition with the dimensions 'r4 consumed from the environment dimension 'm, and 'mtr' splits 'm into the kept dimensions 't and the consumed ones 'r4.  The game is to build a degeneracy that we can apply to the m-dimensional environment 'env' so that we can shift it by the plusmap 'ra' and evaluate the corresponding stored term.  That means we need to get an environment whose dimension is something+r34.  We start by adding r3, and then apply a bunch of permutations.
       m + r3
       ≅ (t + r4) + r3    (mtr)
       ≅ t + (r4 + r3)
       ≅ t + (r3 + r4)
       ≅ t + r34          (rr)
   The stored term indexed by the term-level pbij is s4-dimensional (its result dimension), so evaluating it in the resulting t-dimensional environment yields an object of dimension t + s4. *)
let rec degenerate_shift_env : type gmode m ag t r3 r4 r34 ra.
    (gmode, m, ag) env ->
    (r3, r4, r34) shuffle ->
    (m, t, r4) insertion ->
    (r34, ag, ra, gmode) plusmap ->
    (gmode, t, ra) env =
 fun env rr mtr ra ->
  let m = dim_env env in
  let r3 = left_shuffle rr in
  let (Plus mr3) = D.plus r3 in
  let plusr3 = plus_deg m (D.plus_zero m) mr3 (deg_zero r3) in
  let env1 = act_env env (opt_op_of_deg plusr3) in
  (* env1 has dimension m + r3 *)
  shift_env_after_plus env1 m mr3 rr mtr ra

(* The tail of degenerate_shift_env, from the point where the environment already carries the 'r3 extra dimensions.  Split out because readback supplies those dimensions from a degenerated *context* (where they are fresh variables) rather than by degenerating the ambient environment. *)
and shift_env_after_plus : type gmode m ag t r3 r4 r34 ra mr3.
    (gmode, mr3, ag) env ->
    m D.t ->
    (m, r3, mr3) D.plus ->
    (r3, r4, r34) shuffle ->
    (m, t, r4) insertion ->
    (r34, ag, ra, gmode) plusmap ->
    (gmode, t, ra) env =
 fun env1 _m mr3 rr mtr ra ->
  let r3 = left_shuffle rr in
  let r4 = cod_right_ins mtr in
  let (Plus tr4) = D.plus r4 in
  let mtrp = deg_of_perm (perm_inv (perm_of_ins_plus mtr tr4)) in
  let (Plus tr4_r3) = D.plus r3 in
  let env2 = act_env env1 (opt_op_of_deg (deg_plus mtrp mr3 tr4_r3)) in
  (* env2 has dimension (t + r4) + r3 *)
  let (Plus r4r3) = D.plus r3 in
  let (Plus r3r4) = D.plus r4 in
  let t_r4r3 = D.plus_assocr tr4 r4r3 tr4_r3 in
  let (Plus t_r3r4) = D.plus (D.plus_out r3 r3r4) in
  let rrswap = swap_deg r3r4 r4r3 in
  let t = cod_left_ins mtr in
  let env3 = act_env env2 (opt_op_of_deg (plus_deg t t_r4r3 t_r3r4 rrswap)) in
  (* env3 has dimension t + (r3 + r4). *)
  let r34 = out_shuffle rr in
  let (Plus t_r34) = D.plus r34 in
  let drr = plus_deg t t_r3r4 t_r34 (deg_of_shuffle rr r3r4) in
  let env4 = act_env env3 (opt_op_of_deg drr) in
  (* env4 has dimension t + r34 *)
  Shift (env4, t_r34, ra)

type ('mode, _, _) act_inst_canonical =
  | Act_inst_canonical :
      ('mode, 'm, 'k, 'mk, 'e, 'n) inst_canonical
      -> ('mode, 'k, 'n) act_inst_canonical

type ('mode, _, _, _) acted_instargs =
  | Acted_instargs :
      ('m, 'n) deg * ('m, 'j, 'mj, 'mode normal) TubeOf.t * ('m D.pos, 'p) Perhaps.t
      -> ('mode, 'n, 'j, 'p) acted_instargs

type ('mode, _) ty_acted_instargs =
  | Ty_acted_instargs :
      ('m, 'n) deg * (D.zero, 'm, 'm, 'mode normal) TubeOf.t
      -> ('mode, 'n) ty_acted_instargs

(* Act on a cube of objects *)

type ('mode, 'cod, 'a, 'b) actor = {
  act : 'm 'n 'mu1 'mu2. 'a -> ('m, 'n) deg -> ('mode, 'mu1, 'mu2, 'cod) Modalcell.t -> 'b;
}

let act_cube : type mode mu1 mu2 cod a b m n.
    (mode, cod, a, b) actor ->
    (n, a) CubeOf.t ->
    (m, n) deg ->
    (mode, mu1, mu2, cod) Modalcell.t ->
    (m, b) CubeOf.t =
 fun actor xs fa cell ->
  CubeOf.build (dom_deg fa)
    {
      build =
        (fun fb ->
          let (Op (fd, fc)) = deg_sface fa fb in
          actor.act (CubeOf.find xs fd) fc cell);
    }

module Act = struct
  (* When acting on a cube of variables that's at least partially split up into ordinary variables, we have a problem if the degeneracy mixes up the dimensions that are ordinary with the dimensions that are cube.  We could get around this by storing an 'insertion' rather than a D.plus in a 'variables', but we wouldn't be able to *use* that usefully anywhere, since there's no way to create a partially-cube variable in syntax.  So instead, if the dimensions get mixed up we just give up the split and make it fully-cube using only the previous top variable.  *)
  let act_variables : type m n. n variables -> (m, n) deg -> m variables =
   fun (Variables (_, nk, vars)) s ->
    match deg_perm_of_plus nk s with
    | None_deg_perm_of_plus ->
        let m = dom_deg s in
        Variables (m, D.plus_zero m, NICubeOf.singleton (NICubeOf.find_top vars))
    (* If the degeneracy doesn't mix up the ordinary and cube dimensions, it still might permute the ordinary ones.  I'm not positive that it makes sense to throw away the degeneracy part here and the permutation part below, but this is the best I can think of.  If it doesn't end up making sense, we may have to revert to making it fully-cube as above. *)
    | Deg_perm_of_plus (ml, s, p) ->
        let m = dom_deg s in
        let module Build = NICubeOf.Traverse (struct
          type 'acc t = unit
        end) in
        let (Wrap (vars, _)) =
          Build.build_left (D.plus_right ml)
            {
              build =
                (fun fa () ->
                  let (Face (fb, _)) = perm_sface p fa in
                  Fwrap (NFamOf (NICubeOf.find vars fb), ()));
            }
            () in
        Variables (m, ml, vars)

  type (_, _, _, _, _) act_pi =
    | Act_pi :
        ('k, 'n) deg
        * ('dom, 'modality, 'mode, 'k, 'm) Modality.filter_dim
        * ('k, ('dom, kinetic) value) CubeOf.t
        * ('m, 'mode * 'modality * 'dom) BindCube.t
        -> ('n, 'm, 'dom, 'modality, 'mode) act_pi

  let rec act_value : type cod mu1 mu2 mode m n status.
      (mode, status) value ->
      (m, n) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, status) value =
   fun v s c ->
    match v with
    | Neu { head; args; value; ty } ->
        (* We act on the applications from the outside (last) to the inside, since the degeneracy has to be factored and may leave neutral insertions behind.  The resulting inner degeneracy then acts on the head. *)
        let Any_deg s', Wrap hc, args = act_apps args s c in
        let head = act_neu_head head s' hc in
        (* We act on the value separately with the original s, since it is a "value" of the entire application spine, not just the head. *)
        let value = act_lazy_eval value s c in
        (* And we "act" on the type with the other kind of action that permutes the instantiated arguments, and by the original s since it is the type of the entire application spine.  We are careful not to force the original type until the acted type is itself demanded, since computing types of acted terms can cascade (the type's own spine contains normals whose types are acted in turn) and the acted type is frequently never inspected. *)
        let ty = lazy (act_ty v (Lazy.force ty) s c) in
        Neu { head; args; value; ty }
    | Lam (x, filter, body) ->
        let (Of fa) = deg_plus_to s (dim_binder body) ~on:"lambda" in
        let (Filter_deg (fa', filter')) = Modality.filter_deg filter fa in
        Lam (act_variables x fa', filter', act_binder body fa c)
    | Struct
        (type p k pk et)
        ({ fields; ins; energy; eta } : (mode, p, k, pk, status, et) struct_args) ->
        let (Insfact_comp_ext
               (type q l ql j z)
               ((deg0, new_ins, _, _) :
                 (q, p) deg * (ql, q, l) insertion * (k, j, l) D.plus * (m, z, ql) D.plus)) =
          insfact_comp_ext ins s in
        (* A modal field whose (left adjoint) modality is nonparametric disappears at any dimension it filters nontrivially, so a tuple at such a dimension omits it (see Check.check_field); thus so must a degeneration of a tuple to such a dimension. *)
        let q = dom_deg deg0 in
        let fields =
          Bwd.Bwd.filter
            (fun (StructfieldAbwd.Entry (_, sfld) : (mode * p * status * et) StructfieldAbwd.entry)
               ->
              match sfld with
              | Structfield.Lower (adj, _, _) ->
                  let (Has_filter filter) = Modality.filter (Modalcell.adj_left adj) q in
                  Option.is_some (Modality.filter_is_trivial q filter)
              | Structfield.Higher _ -> true)
            fields in
        let fields = act_structfield_abwd deg0 c fields in
        Struct { fields; ins = new_ins; energy; eta }
    | Constr (name, dim, args) ->
        let (Of fa) = deg_plus_to s dim ~on:"constr" in
        Constr
          ( name,
            dom_deg fa,
            List.map
              (fun (Value.Modal (filter, tm)) ->
                let (Filter_deg (fa, filter)) = Modality.filter_deg filter fa in
                let (Wrap newc) =
                  Modalcell.hcomp_wrapped c (Modalcell.id (Modality.filter_modality filter)) in
                Value.Modal (filter, act_cube { act = (fun x s c -> act_value x s c) } tm fa newc))
              args )
    | Canonical ic ->
        let (Act_inst_canonical newic) = act_inst_canonical ic s c in
        Canonical newic

  and act_inst_canonical : type mode mu1 mu2 cod m k mk e n a b.
      (mode, m, k, mk, e, n) inst_canonical ->
      (a, b) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, k, n) act_inst_canonical =
   fun { mode; canonical; tyargs; ins; fields; inst_fields } s cell ->
    let (Acted_instargs (fa, new_tyargs, None)) = act_instargs tyargs s cell None in
    let fb = deg_plus fa (TubeOf.plus tyargs) (TubeOf.plus new_tyargs) in
    let (Insfact_comp (fc, new_ins)) = insfact_comp ins fb in
    let new_c = act_canonical canonical fc cell in
    let new_fields = act_structfield_abwd fb cell fields in
    let new_inst_fields = Option.map (act_structfield_abwd fa cell) inst_fields in
    Act_inst_canonical
      {
        mode;
        canonical = new_c;
        tyargs = new_tyargs;
        ins = new_ins;
        fields = new_fields;
        inst_fields = new_inst_fields;
      }

  and act_structfield : type mode mu1 mu2 cod p q i status et.
      (q, p) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (i, mode * p * status * et) Structfield.t ->
      (i, mode * q * status * et) Structfield.t =
   fun deg0 cell sfld ->
    match sfld with
    (* For a lower structfield, we act in a straightforward way on each (lazy) value.  For a modal field, whose value lives behind a lock by the right adjoint, the cell gets prewhiskered by that right adjoint. *)
    | Lower (adj, v, lbl) -> (
        match Modalcell.compare_adjunction_id adj with
        | Eq -> Lower (adj, act_lazy_eval v deg0 cell, lbl)
        | Neq ->
            let (Wrap cell) = Modalcell.prewhisker_wrapped cell (Modalcell.adj_right adj) in
            Lower (adj, act_lazy_eval v deg0 cell, lbl))
    (* For a higher modal field, whose stored data lives behind a lock by the right adjoint, the cell gets prewhiskered by that right adjoint, exactly as for a lower field. *)
    | Higher (lazy { adj; vals; intrinsic; plusdim; env; deg = deg1; terms }) -> (
        match Modalcell.compare_adjunction_id adj with
        | Eq ->
            Higher
              (lazy (act_higher_structfield adj deg0 cell vals intrinsic plusdim env deg1 terms))
        | Neq ->
            let (Wrap cell) = Modalcell.prewhisker_wrapped cell (Modalcell.adj_right adj) in
            Higher
              (lazy (act_higher_structfield adj deg0 cell vals intrinsic plusdim env deg1 terms)))

  and act_higher_structfield : type mode f g gmode mu1 mu2 cod m n mn ag p q i.
      (mode, f, g, gmode) Modalcell.adjunction ->
      (q, p) deg ->
      (gmode, mu1, mu2, cod) Modalcell.t ->
      (p, i, (gmode, potential) lazy_eval option) InsmapOf.t ->
      i D.t ->
      (m, n, mn) D.plus ->
      (gmode, m, ag) env ->
      (p, mn) deg ->
      (n, i, gmode * ag) PlusPbijmap.t ->
      (mode, f, g, gmode, m, n, mn, q, i, ag) Structfield.higher_data =
   fun adj deg0 cell vals intrinsic plusdim env deg1 terms ->
    (* Now we want to change p to q by acting by fa : (q, p) deg.  We'll keep almost everything the same and simply compose deg with fa.  The sticky bit is to update vals, which has to become an Insmap with evaluation dimension q rather than p. *)
    let deg = comp_deg deg1 deg0 in
    (* The modal key acts on the stored environment by prekeying it, so that values rebuilt from 'terms' (either below or by a later action) incorporate it.  The old 'vals' do not include this key, so we act on them by it separately below. *)
    let env = prekey_env env cell in
    let vals =
      InsmapOf.build (dom_deg deg0) intrinsic
        {
          build =
            (fun (type s) (ins : (q, s, i) insertion) ->
              (* First we unfactor this q-insertion through deg0 to get a partial bijection from p to i. *)
              let (Deg_comp_ins
                     (type s2 r2 h2)
                     ((ins2, shuf2, deg2) :
                       (p, s2, h2) insertion * (r2, h2, i) shuffle * (s, s2) deg)) =
                deg_comp_ins deg0 ins in
              let r2 = left_shuffle shuf2 in
              (* If this partial bijection is itself just an insertion, then we can simply use it as an index into the old vals and act in a simple way, as we did for lower structfields. *)
              match D.compare_zero r2 with
              | Zero ->
                  let Eq = eq_of_zero_shuffle shuf2 in
                  (* Note we have to act by deg2 here, not by deg0, since the field *values* only have the corresponding 'result dimension. *)
                  Option.map (fun v -> act_lazy_eval v deg2 cell) (InsmapOf.find ins2 vals)
              | Pos _s -> (
                  (* Otherwise, we have to look into the 'terms' to find something to evaluate.  We start by further unfactoring through the composite degeneracy 'deg' and 'plusdim' to get down to the original record dimension 'n and evaluation dimension 'm.  *)
                  let (Deg_comp_ins
                         (type s3 r3 h3)
                         ((ins3, shuf3, deg3) :
                           (mn, s3, h3) insertion * (r3, h3, i) shuffle * (s, s3) deg)) =
                    deg_comp_ins deg ins in
                  (* The dimensions that disappear in this degeneracy, and hence will have to be added back in, are those added by the degeneracy deg3 (s - s3) and those in the remaining dimensions r3. *)
                  let (Unplus_pbij
                         (type s4 h4 r4 r34 t)
                         ((ins4, shuf4, rr, mtr, _ts) :
                           (n, s4, h4) insertion
                           * (r34, h4, i) shuffle
                           * (r3, r4, r34) shuffle
                           * (m, t, r4) insertion
                           * (t, s4, s3) D.plus)) =
                    unplus_pbij (dim_env env) plusdim ins3 shuf3 in
                  match PlusPbijmap.find (Pbij (ins4, shuf4)) terms with
                  | None -> None
                  | Some
                      (PlusFam
                         (type ra)
                         ((ra, tm) : (r34, ag, ra, gmode) plusmap * (gmode, ra, potential) term)) ->
                      (* We degenerate and shift the environment so that the term 'tm' can be evaluated in it.  (Note that 'tm' is s4-dimensional as that is the result dimension of the pbij that indexes it.)  The resulting environment env5 has dimension t, so when we evaluate 'tm' in it, we get an object of dimension t + s4, which is equal to s3.  Therefore, we can act on it by deg3 to get an s-dimensional object, which is what we want.  The current key cell is already incorporated in env5 by the prekey above, so we act by only an identity cell here. *)
                      let env5 = degenerate_shift_env env rr mtr ra in
                      Some
                        (act_lazy_eval (lazy_eval env5 tm) deg3
                           (Modalcell.id2 (Modalcell.hsrc cell)))));
        } in
    { adj; vals; intrinsic; plusdim; env; deg; terms }

  and act_structfield_abwd : type mode mu1 mu2 cod p q status et.
      (q, p) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode * p * status * et) StructfieldAbwd.t ->
      (mode * q * status * et) StructfieldAbwd.t =
   fun deg cell fields ->
    Mbwd.mmap
      (fun [ StructfieldAbwd.Entry (fld, sfld) ] ->
        StructfieldAbwd.Entry (fld, act_structfield deg cell sfld))
      [ fields ]

  and act_evaluation : type mode mu1 mu2 cod m n s.
      (mode, s) evaluation ->
      (m, n) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, s) evaluation =
   fun tm s c ->
    match tm with
    | Unrealized None -> Unrealized None
    (* Acting on a stuck evaluation just delays the action (see Value.stuck). *)
    | Unrealized (Some (Stuck_neu (head, spine))) ->
        Unrealized (Some (Stuck_neu (head, stuck_act spine s c)))
    | Realize tm -> Realize (act_value tm s c)
    | Val tm -> Val (act_value tm s c)

  (* Add a delayed action to the outside of a stuck spine, composing it with one that is already there. *)
  and stuck_act : type hmode mode any mu1 mu2 cod m n.
      (hmode, mode, any) stuck_spine ->
      (m, n) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (hmode, mode, any) stuck_spine =
   fun spine s c ->
    match (is_id_deg s, Modalcell.compare_id2 c) with
    | Some _, Eq -> spine
    | _ -> (
        match spine with
        | Stuck_act (spine, s', c') ->
            let (DegExt (_, _, fa)) = comp_deg_extending s' s in
            let (Wrap newc) = key_vcomp c c' in
            Stuck_act (spine, fa, newc)
        | _ -> Stuck_act (spine, s, c))

  (* Split a final instantiation off a stuck spine, if there is one, pushing any action delayed outside it inside it. *)
  and stuck_split_inst : type hmode mode any.
      (hmode, mode, any) stuck_spine -> (hmode, mode) stuck_split_inst = function
    | Stuck_emp -> No_inst Stuck_emp
    | Stuck_app (_, Arg _) as spine -> No_inst spine
    | Stuck_app (_, Field _) as spine -> No_inst spine
    | Stuck_app (spine, Inst (k, args)) -> Has_inst (spine, k, args)
    | Stuck_act (spine, s, c) -> (
        match stuck_split_inst spine with
        | No_inst spine -> No_inst (stuck_act spine s c)
        | Has_inst (spine, k, args) ->
            let (Acted_instargs (fa, args, None)) = act_instargs args s c None in
            Has_inst (stuck_act spine fa c, k, args))

  and stuck_uninst : type hmode mode any.
      (hmode, mode, any) stuck_spine -> (hmode, mode, noninst) stuck_spine =
   fun spine ->
    match stuck_split_inst spine with
    | No_inst spine -> spine
    | Has_inst (spine, _, _) -> spine

  (* Push all the delayed actions in a stuck spine through its entries into its head, giving an ordinary application spine.  The action being pushed in, if any, is the composite of all those delayed outside the current point. *)
  and push_stuck_spine : type hmode mode any a b mu1 mu2 cod.
      (hmode, potential) head ->
      (hmode, mode, any) stuck_spine ->
      ((a, b) deg * (mode, mu1, mu2, cod) Modalcell.t) option ->
      (hmode, potential) head * (hmode, mode, any, live) apps =
   fun head spine pending ->
    match (spine, pending) with
    | Stuck_emp, None -> (head, Emp)
    | Stuck_emp, Some (s, c) -> (act_head head s c, Emp)
    | Stuck_act (spine, s, c), None -> push_stuck_spine head spine (Some (s, c))
    | Stuck_act (spine, s', c'), Some (s, c) ->
        let (DegExt (_, _, fa)) = comp_deg_extending s' s in
        let (Wrap newc) = key_vcomp c c' in
        push_stuck_spine head spine (Some (fa, newc))
    | Stuck_app (spine, e), None ->
        let head, apps = push_stuck_spine head spine None in
        (head, Snoc (apps, e))
    | Stuck_app (spine, e), Some (s, c) ->
        let Any_deg s, Wrap c, e = act_apps_entry e s c in
        let head, apps = push_stuck_spine head spine (Some (s, c)) in
        (head, Snoc (apps, e))

  and act_env_deg : type mode m n b mu1 mu2 cod.
      (mode, n, b) env -> (m, n) deg -> (mode, mu1, mu2, cod) Modalcell.t -> (mode, m, b) env =
   fun env s cell ->
    let env = act_env env (opt_op_of_deg s) in
    let env = prekey_env env cell in
    env

  and act_canonical : type mode mu1 mu2 cod m n i.
      (mode, n, i) canonical ->
      (m, n) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, m, i) canonical =
   fun tm fa cell ->
    (* Unlike degeneracy actions, modal key actions do not change the *identity* of a canonical type, only the *arguments* it is applied to.  Therefore, the modal cell is ignored when acting on a universe, it only acts on the domains and codomains of a pi-type, and on the indices of a datatype and their types (tyfam). *)
    match tm with
    | UU (mode, _) -> UU (mode, dom_deg fa)
    | Pi { x; filter; doms; cods } ->
        let (Act_pi (fb, filter, doms, cods)) = act_pi filter doms cods fa cell in
        Pi { x = act_variables x fb; filter; doms; cods }
    | Data { dim = _; tyfam; indices; constrs; recursive; hints } ->
        let tyfam = act_lazy_eval tyfam fa cell in
        let indices =
          Fillvec.map
            (fun ixs -> act_cube { act = (fun x s c -> act_normal x s c) } ixs fa cell)
            indices in
        let constrs = Abwd.map (fun con -> act_dataconstr con fa cell) constrs in
        Data { dim = dom_deg fa; tyfam; indices; constrs; recursive; hints }
    | Codata { eta; opacity; hints; env; fields } ->
        let env = act_env_deg env fa cell in
        Codata { eta; opacity; hints; env; fields }

  and act_dataconstr : type mode mu1 mu2 cod m n.
      (mode, n) dataconstr ->
      (m, n) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, m) dataconstr =
   fun (Dataconstr { env; ty; fnty }) s cell ->
    let env = act_env_deg env s cell in
    Dataconstr { env; ty; fnty = act_lazy_eval fnty s cell }

  (* act_binder assumes that the degeneracy has exactly the correct codomain.  So if it doesn't, the caller should call deg_plus_to first. *)
  and act_binder : type mode modality dom mn kn s mu1 mu2 cod.
      (mode, modality, dom, mn, s) binder ->
      (kn, mn) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, modality, dom, kn, s) binder =
   fun (Bind { env; modality; filter; ins; body }) fa c ->
    let (Insfact_comp (fc, ins)) = insfact_comp ins fa in
    let env = act_env_deg env fc c in
    Bind { env; modality; filter; ins; body }

  and act_normal : type mode mu1 mu2 cod a b.
      mode normal -> (a, b) deg -> (mode, mu1, mu2, cod) Modalcell.t -> mode normal =
   fun ({ tm; ty } as nf) s c ->
    (* The public act_* entry points below are wrapped in short_circuit, but the recursive calls within this module are not, and act_apps factors the degeneracy per face, so a residual identity arrives here very often (96% of calls on a 3-dimensional Pi-type lift).  Re-testing here avoids rebuilding an identical normal, and in particular avoids allocating the deferred type-action thunk. *)
    match (is_id_deg s, Modalcell.compare_id2 c) with
    | Some _, Eq -> nf
    | _ -> { tm = act_value tm s c; ty = lazy (act_ty tm (Lazy.force ty) s c) }

  (* When acting on a neutral or normal, we also need to specify the type of the output.  This *isn't* act_value on the original type; instead the type is required to be fully instantiated and the operator acts on the *instantiated* dimensions, in contrast to how act_value on an instantiation acts on the *uninstantiated* dimensions (as well as the instantiated term).  This function computes this "type of acted terms".  In general, it has to be passed the term as well as the type because the instantiation of the result may involve that term, e.g. if x : A then refl x : Id A x x; but we allow that term to be omitted in case the degeneracy is a pure symmetry in which case this doesn't happen. *)
  and gact_ty : type mode mu1 mu2 cod a b.
      ?err:dim_err ->
      (mode, kinetic) value option ->
      (mode, kinetic) value ->
      (a, b) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, kinetic) value =
   fun ?err tm tmty s cell ->
    (* We have to normalize the type in order to be sure of exposing the instantiations.  But we can't use view_type, because that discards information and we need to reconstruct the acted type. *)
    match view_term tmty with
    | Lam _ | Struct _ | Constr _ -> fatal (Anomaly "invalid term: not a type to act on")
    (* If the type is failed, so is the type of the acted term. *)
    | Neu { head = Failed mode; args = Emp; _ } -> failed_type mode
    (* The type must be UU 0, since this IS a TYPE (that has elements).  But we don't bother checking that it is. *)
    | Neu { head = Live head; args; value; ty } ->
        (* Pull off the instantiation, perhaps empty, from the end of the arguments. *)
        let base_args, Full_tube inst_args =
          match args with
          | Snoc (base_args, Inst (_, inst_args)) -> (
              match D.compare_zero (TubeOf.uninst inst_args) with
              | Zero ->
                  let Eq =
                    D.plus_uniq (TubeOf.plus inst_args) (D.zero_plus (TubeOf.inst inst_args)) in
                  ( (base_args : (_, mode, noninst, live) apps),
                    (TubeOf.Full_tube inst_args : mode normal TubeOf.full) )
              | Pos _ -> fatal (Dimension_mismatch ("act_ty", TubeOf.uninst inst_args, D.zero)))
          | Snoc (_, Arg _) -> (args, TubeOf.Full_tube (TubeOf.empty D.zero))
          | Snoc (_, Field _) -> (args, TubeOf.Full_tube (TubeOf.empty D.zero))
          | Emp -> (args, TubeOf.Full_tube (TubeOf.empty D.zero)) in
        let (Ty_acted_instargs (fa, new_inst_args)) =
          gact_ty_instargs ?err tm tmty inst_args s cell in
        (* Now we act on the rest of the spine in the ordinary way.  The cell for the head is the one returned by act_apps, which has been prewhiskered by the left adjoints of any modal field projections in the spine. *)
        let Any_deg fa, Wrap hcell, new_base_args = act_apps base_args fa cell in
        let head = act_head head fa hcell in
        (* And put back on the instantiation, if it's nontrivial.  (It should always be nontrivial unless 's' was the identity degeneracy of D.zero, which should be prevented by short-circuiting.) *)
        let (Any args) =
          match D.compare_zero (TubeOf.inst new_inst_args) with
          | Zero -> Any base_args
          | Pos k -> Any (Snoc (new_base_args, Inst (k, new_inst_args))) in
        (* Since we've normalized the type already, its 'value' can't be a 'Realize'; it must be a Val Canonical or an Unrealized.  In the Canonical case, we act on its instantiation arguments (which should really be the same arguments) in the same way.  We defer this computation, since it forces the type's stored value and rebuilds its instantiation tube, and the acted type's value is frequently never inspected; any dimension errors were already reported by the eager action on the outer instantiation arguments above, which are the same arguments. *)
        let value =
          defer @@ fun () ->
          match force_eval value with
          | Realize _ -> fatal (Anomaly "Realize in normalized type in act_ty")
          | Unrealized None -> Unrealized None
          (* A stuck type is acted on in the same way as its spine: the part before its instantiation by fa, and then the new instantiation.  Its spine was built entry by entry along with that of the neutral, so it ends with an instantiation exactly when the neutral's does. *)
          | Unrealized (Some (Stuck_neu (shead, spine))) -> (
              let base = stuck_act (stuck_uninst spine) fa cell in
              match D.compare_zero (TubeOf.inst new_inst_args) with
              | Zero -> Unrealized (Some (Stuck_neu (shead, base)))
              | Pos k ->
                  Unrealized (Some (Stuck_neu (shead, Stuck_app (base, Inst (k, new_inst_args))))))
          | Val
              (Canonical { mode; canonical = c; tyargs = ctyargs; ins; fields = _; inst_fields = _ })
            -> (
              match D.compare_zero (TubeOf.uninst ctyargs) with
              | Zero ->
                  let Eq = D.plus_uniq (TubeOf.plus ctyargs) (D.zero_plus (TubeOf.inst ctyargs)) in
                  let (Ty_acted_instargs (fa, new_ctyargs)) =
                    gact_ty_instargs ?err tm tmty ctyargs s cell in
                  let (Insfact_comp (fc, new_ins)) = insfact_comp ins fa in
                  let new_c = act_canonical c fc cell in
                  (* We drop all the fibrancy fields, since once something "is a type" we don't need it to be in Fib any more. *)
                  Val
                    (Canonical
                       {
                         mode;
                         canonical = new_c;
                         tyargs = new_ctyargs;
                         ins = new_ins;
                         fields = Emp;
                         inst_fields = None;
                       })
              | Pos _ -> fatal (Anomaly "non fully instantiated type in act_ty"))
          | Val _ -> fatal (Anomaly "non-canonical potential value in act_ty") in
        Neu { head = Live head; args; value; ty }

  (* Subroutine of gact_ty that acts on the instantiation arguments of a type, keeping them a full tube. *)
  and gact_ty_instargs : type mode mu1 mu2 cod a b n.
      ?err:dim_err ->
      (mode, kinetic) value option ->
      (mode, kinetic) value ->
      (D.zero, n, n, mode normal) TubeOf.t ->
      (a, b) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, n) ty_acted_instargs =
   fun ?err tm tmty inst_args s cell ->
    (* We check that the degeneracy can be extended to match the instantiation dimension.  If this fails, it is sometimes a bug, but sometimes a user error, e.g. when trying to symmetrize a 1-dimensional thing.  So we allow the caller to provide the error code. *)
    let (Of fa) = deg_plus_to s (TubeOf.inst inst_args) ?err ~on:"instantiated type" in
    (* We build the new arguments by factorization and action.  Note that the one missing face would be "act_value tm s", which would be an infinite loop in case tm is a neutral.  (Hence why we can't just call act_cube and then take the boundary.) *)
    let new_inst_args =
      TubeOf.build D.zero
        (D.zero_plus (dom_deg fa))
        {
          build =
            (fun fb ->
              let (Op (fd, fc)) = deg_sface fa (sface_of_tface fb) in
              let ftm =
                (* The arguments of a full instantiation are missing only the top face, which is filled in by the term belonging to it. *)
                match (pface_of_sface fd, tm) with
                | `Proper fd, _ -> TubeOf.find inst_args fd
                | `Id Eq, Some tm -> { tm; ty = Lazy.from_val tmty }
                | `Id Eq, None ->
                    fatal (Anomaly "term missing in instantiated act_ty by non-symmetry") in
              act_normal ftm fc cell);
        } in
    Ty_acted_instargs (fa, new_inst_args)

  (* Version of gact_ty that always takes the term value. *)
  and act_ty : type mode mu1 mu2 cod a b.
      ?err:dim_err ->
      (mode, kinetic) value ->
      (mode, kinetic) value ->
      (a, b) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, kinetic) value =
   fun ?err tm tmty s c -> gact_ty ?err (Some tm) tmty s c

  and act_neu_head : type mode fail mu1 mu2 cod a b.
      (mode, fail) neu_head ->
      (a, b) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (mode, fail) neu_head =
   fun ne s c ->
    match ne with
    (* A failed term remains failed.  Its value, which raises an error when forced, is acted on separately (see act_value). *)
    | Failed mode -> Failed mode
    | Live head -> Live (act_head head s c)

  (* Action on a head *)
  and act_head : type mode s mu1 mu2 cod a b.
      (mode, s) head -> (a, b) deg -> (mode, mu1, mu2, cod) Modalcell.t -> (mode, s) head =
   fun ne s c ->
    match ne with
    (* To act on a variable, we accumulate the delayed actions, extending if necessary to match. *)
    | Var { level; deg; key } -> (
        let (DegExt (_, _, deg)) = comp_deg_extending deg s in
        match Modalcell.compare_id2 c with
        | Eq -> Var { level; deg; key }
        | Neq -> (
            match Modality.factor (Modalcell.vtgt key) (Modalcell.vsrc c) with
            | Some (Factor (k, comp)) ->
                let (Wrap key) = Modalcell.vcomp_extending k comp c key in
                Var { level; deg; key }
            | None ->
                fatal
                  (Anomaly
                     ("act_head: codomain of "
                     ^ Modalcell.to_string key
                     ^ " doesn't factor through domain of "
                     ^ Modalcell.to_string c))))
    (* To act on a constant, we push as much of the degeneracy through the insertion as possible.  The actual degeneracy that gets pushed through doesn't matter, since it just raises the constant to an even higher dimension, and that dimension is stored in the insertion.  The key is actually completely ignored, since keys act by simply pushing through to variables, and constant have no variables in them. *)
    | Const { name; ins } ->
        let (Insfact_comp_ext (_, ins, _, _)) = insfact_comp_ext ins s in
        Const { name; ins }
    (* Acting on a metavariable is similar to a constant, but now the inner degeneracy acts on the stored environment, as does the key. *)
    | Meta { meta; env; ins } ->
        let (Insfact_comp_ext (deg, ins, _, _)) = insfact_comp_ext ins s in
        let env = act_env_deg env deg c in
        Meta { meta; env; ins }
    | UU (mode, nk) ->
        let (Of fa) = deg_plus_to s nk ~on:"universe head" in
        UU (mode, dom_deg fa)
    | Pi { x; filter; doms; cods } ->
        let (Of fa) = deg_plus_to s (BindCube.dim cods) ~on:"pi-type head" in
        let (Act_pi (fb, filter, doms, cods)) = act_pi filter doms cods fa c in
        Pi { x = act_variables x fb; filter; doms; cods }
    (* A stuck match stays stuck in the acted environment, so we can push the action into it.  The environment of a stuck match has the dimension of the evaluation (Shift and Unshift change the dimension of the environment that the match itself is evaluated in, not just of its result), and an evaluation is only ever acted on by a degeneracy whose codomain is its dimension.  But since evaluations aren't indexed by their dimension we have to check this. *)
    | Stuck { env; tm; display } ->
        let (Of fa) = deg_plus_to s (dim_env env) ~on:"stuck match" in
        Stuck { env = act_env_deg env fa c; tm; display }

  and act_pi : type dom modality mode mu1 mu2 cod m n k.
      (dom, modality, mode, k, n) Modality.filter_dim ->
      (k, (dom, kinetic) value) CubeOf.t ->
      (n, mode * modality * dom) BindCube.t ->
      (m, n) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (k, m, dom, modality, mode) act_pi =
   fun filter doms cods fa c ->
    let mi = dom_deg fa in
    let (Filter_deg (fa', filter')) = Modality.filter_deg filter fa in
    let modality = Modality.filter_modality filter in
    let doms' =
      let (Wrap cm) = Modalcell.prewhisker_wrapped c modality in
      act_cube { act = (fun x s c -> act_value x s c) } doms fa' cm in
    let cods' =
      BindCube.build mi
        {
          build =
            (fun fb ->
              let (Op (fc, fd)) = deg_sface fa fb in
              let (BindFam codc) = BindCube.find cods fc in
              (* The codomain binder gets the un-whiskered cell, since its captured environment is at the ambient mode; only the bound variable is under the domain modality, and it is unaffected by the prekey. *)
              BindFam (act_binder codc fd c));
        } in
    Act_pi (fa', filter', doms', cods')

  (* Action on a Bwd of applications (each of which is just the argument and its boundary).  Pushes the degeneracy past the stored insertions, factoring it each time and leaving an appropriate insertion on the outside.  Also returns the innermost degeneracy and key cell, for acting on the head with: the cell gets prewhiskered by the left adjoint each time it crosses a modal field projection. *)
  and act_apps : type hmode mode mu1 mu2 cod a b any fail.
      (hmode, mode, any, fail) apps ->
      (a, b) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      any_deg * hmode Modalcell.cod2_wrapped * (hmode, mode, any, fail) apps =
   fun apps s c ->
    match apps with
    | Emp -> (Any_deg s, Wrap c, Emp)
    | Snoc (rest, e) ->
        let Any_deg s, Wrap c, e = act_apps_entry e s c in
        let new_s, new_c, new_rest = act_apps rest s c in
        (new_s, new_c, Snoc (new_rest, e))

  (* Action on a single entry of an application spine, returning the acted entry and the degeneracy and cell to push into the spine it extends. *)
  and act_apps_entry : type mode1 mode2 mu1 mu2 cod a b any inst.
      (mode1, mode2, any, inst) apps_entry ->
      (a, b) deg ->
      (mode2, mu1, mu2, cod) Modalcell.t ->
      any_deg * mode1 Modalcell.cod2_wrapped * (mode1, mode2, any, inst) apps_entry =
   fun e s c ->
    match e with
    (* To act on an application, we compose the acting degeneracy with the delayed insertion, factor the result into a new insertion to leave outside and a smaller degeneracy to push in, and push the smaller degeneracy action into the application, acting on the function/struct. *)
    | Arg (filter, args, ins) ->
        (* In the function case, we also act on the arguments by factorization of dimensions and by whiskering of keys. *)
        let modality = Modality.filter_modality filter in
        let (Insfact_comp_ext (fa, new_ins, _, _)) = insfact_comp_ext ins s in
        let (Filter_deg (fb, arg_filter)) = Modality.filter_deg filter fa in
        let new_arg =
          let (Wrap newc) = Modalcell.prewhisker_wrapped c modality in
          act_cube { act = (fun x s c -> act_normal x s c) } args fb newc in
        (Any_deg fa, Wrap c, Arg (arg_filter, new_arg, new_ins))
    | Field (filter, fld, fldplus, ins) -> (
        let (Insfact_comp_ext (fa, new_ins, _, _)) = insfact_comp_ext ins s in
        (* Note that we don't need to change the degeneracy on the outside, since it can be extended on the right as needed. *)
        let (Plus new_fldplus) = D.plus (D.plus_right fldplus) in
        (* The spine inside a modal field projection lives at the *filtered* dimension of the field's modality.  So we factor the degeneracy fa (pushed past the outer insertion) through the filter with filter_deg: this yields the smaller degeneracy fb that acts on the filtered inner spine, and the new filter for the acted result. *)
        let (Filter_deg (fb, new_filter)) = Modality.filter_deg filter fa in
        let modality = Modality.filter_modality filter in
        let e = Field (new_filter, fld, new_fldplus, new_ins) in
        (* Crossing a modal field projection, the cell is prewhiskered by the left adjoint, since the spine inside lives behind a lock by it.  For ordinary fields the left adjoint is the identity and the cell passes through unchanged. *)
        match Modality.compare_id modality with
        | Eq -> (Any_deg fb, Wrap c, e)
        | Neq ->
            let (Wrap c) = Modalcell.prewhisker_wrapped c modality in
            (Any_deg fb, Wrap c, e))
    | Inst (dim, args) ->
        let (Acted_instargs (fa, new_args, None)) = act_instargs args s c None in
        (Any_deg fa, Wrap c, Inst (dim, new_args))

  and act_instargs : type mode mu1 mu2 cod a b n j nj p.
      (n, j, nj, mode normal) TubeOf.t ->
      (a, b) deg ->
      (mode, mu1, mu2, cod) Modalcell.t ->
      (n D.pos, p) Perhaps.t ->
      (mode, n, j, p) acted_instargs =
   fun args s c np ->
    (* The action on an instantiation instantiates the same dimension j, but the leftover dimensions are now the domain of the degeneracy. *)
    let j = TubeOf.inst args in
    let n = TubeOf.uninst args in
    let (Of fa) = deg_plus_to s n ~on:"instantiation" in
    let nj = TubeOf.plus args in
    let m = dom_deg fa in
    let (Plus mj) = D.plus j in
    (* The new arguments are obtained by factoring and acting on appropriate original arguments. *)
    let args =
      TubeOf.build m mj
        {
          build =
            (fun fed ->
              let (PFace_of_plus (_, fb, fd)) = pface_of_plus fed in
              let (Op (fe, fs)) = deg_sface fa fb in
              let (Plus q) = D.plus (dom_tface fd) in
              act_normal (TubeOf.find args (sface_plus_pface fe nj q fd)) fs c);
        } in
    match np with
    | None -> Acted_instargs (fa, args, None)
    | Some np -> Acted_instargs (fa, args, Some (pos_deg np fa))

  and act_lazy_eval : type mode mu1 mu2 cod s m n.
      (mode, s) lazy_eval -> (m, n) deg -> (mode, mu1, mu2, cod) Modalcell.t -> (mode, s) lazy_eval
      =
   fun lev s c ->
    match !lev with
    (* An unevaluated term: we compose the outer actions onto the environment and leave the term untouched. *)
    | Deferred_eval (env, tm, ins, key) ->
        let (Insfact_comp_ext (fa, ins, _, _)) = insfact_comp_ext ins s in
        let acted_env = act_env env (opt_op_of_deg fa) in
        (* The stored key is applied to the evaluated value when forcing, and the new cell acts on the result of that, so the stored key is applied first in the composite. *)
        let (Wrap newkey) = key_vcomp c key in
        ref (Deferred_eval (acted_env, tm, ins, newkey))
    (* A pending action on something else: we compose the two actions, still acting on the same shared inner value. *)
    | Applied (inner, Action (s', key)) ->
        let (DegExt (_, _, fa)) = comp_deg_extending s' s in
        let (Wrap newkey) = key_vcomp c key in
        ref (Applied (inner, Action (fa, newkey)))
    (* Otherwise, and in particular when there is a pending argument spine, we do not push the action eagerly through the spine: that would duplicate the work of acting on the neutral's own arguments, and produce a fresh deferral not sharing its forced result with the original.  Instead we defer the action outside the whole spine, forcing the original (whose result is then cached and shared by all acted copies) and acting on the result. *)
    | Applied (_, Apps _) | Deferred _ | Ready _ -> ref (Applied (lev, Action (s, c)))
end

let short_circuit : type mode mu1 mu2 cod m n a.
    (m, n) deg ->
    (mode, mu1, mu2, cod) Modalcell.t ->
    a ->
    ((m, n) deg -> (mode, mu1, mu2, cod) Modalcell.t -> a) ->
    a =
 fun s c x act ->
  match (is_id_deg s, Modalcell.compare_id2 c) with
  | Some _, Eq -> x
  | _ -> act s c

let act_value tm s c = short_circuit s c tm (Act.act_value tm)
let act_normal tm s c = short_circuit s c tm (Act.act_normal tm)
let gact_ty ?err tm ty s c = short_circuit s c ty (Act.gact_ty ?err tm ty)
let act_ty ?err tm ty s c = short_circuit s c ty (Act.act_ty ?err tm ty)
let act_evaluation ev s c = short_circuit s c ev (Act.act_evaluation ev)
let act_lazy_eval v s c = short_circuit s c v (Act.act_lazy_eval v)

let act_value_cube : type mode mu1 mu2 cod a s m n.
    (a -> (mode, s) value) ->
    (n, a) CubeOf.t ->
    (m, n) deg ->
    (mode, mu1, mu2, cod) Modalcell.t ->
    (m, (mode, s) value) CubeOf.t =
 fun force xs s c -> act_cube { act = (fun x s c -> act_value (force x) s c) } xs s c

(* Like apply_lazy for fields.  Was deferred to here since it requires pushing the insertion through with act.  The modality is the left adjoint of the field's adjunction, so the input lives at its source mode and the output at its target mode. *)
let field_lazy : type src f mode s n t i.
    (src, f, mode) Modality.t ->
    (src, s) lazy_eval ->
    i Field.t ->
    (n, t, i) insertion ->
    (mode, s) lazy_eval =
 fun f lev fld fldins ->
  let src = Modality.src f in
  let n, k = (cod_left_ins fldins, cod_right_ins fldins) in
  let (Plus nk) = D.plus k in
  let p = deg_of_perm (perm_inv (perm_of_ins_plus fldins nk)) in
  (* The stored filter is that of the field's modality at the (outer) result dimension n; the inner spine already lives at the filtered dimension.  Trivial for a fresh projection. *)
  let (Has_filter filter) = Modality.filter f n in
  let lev = act_lazy_eval lev p (Modalcell.id2 src) in
  match !lev with
  | Ready (Unrealized None) -> ready (Unrealized None)
  (* A stuck evaluation that remembers where it got stuck is extended by app_eval_entry when forced. *)
  | _ -> ref (Applied (lev, Apps (Field (filter, fld, nk, ins_zero n))))

(* The ordinary application spine of a stuck evaluation, with all its delayed actions pushed into its head. *)
type _ pushed_stuck =
  | Pushed_stuck : ('hmode, potential) head * ('hmode, 'mode, 'any, live) apps -> 'mode pushed_stuck

let stuck_split_inst = Act.stuck_split_inst

let push_stuck : type mode. mode stuck -> mode pushed_stuck =
 fun (Stuck_neu (head, spine)) ->
  let head, apps = Act.push_stuck_spine head spine None in
  Pushed_stuck (head, apps)
