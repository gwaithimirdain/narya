open Dim
open Modal
open Tctx
open Reporter
open Value
open Readback
open Norm

(* Degenerating contexts (for higher inductive and coinductive types).  The degeneracy of a context by a dimension k is a context in which all the n-cubes of variables have been replaced by (k+n)-cubes, whose types are degenerate versions of those in the original context.  Thus, while its raw length is the same, its checked length has k added to all the dimensions.  There is a canonical k-dimensional substitution (environment) from the degenerated context to the original one, which is the universal such substitution exhibiting the degenerated context as a power/cotensor in the dimension-enriched category of contexts.  (The universal property of this power/cotensor is implemented by the Shift operation on environments/substitutions.)

   You might naively think that we could build the degenerated context by iterating through the original one and applying "act" to all the types.  However, the degenerated context has *more level variables* than the original context does, and we need to create these variables and ensure that they appear in all the later types as needed.  Thus, it seems that we really do have to do an eval-readback cycle. *)

module Ordered = struct
  open Ctx.Ordered

  let degenerate_binding : type dom modality mode k l n kn ax b bb.
      int ->
      k D.t ->
      l D.t ->
      (k, n, kn) D.plus ->
      (dom, modality, mode, k, l) Modality.filter_dim ->
      (* Whether the entry is an alias, which doesn't extend the context or the environment. *)
      (modality, n, b, bb) vars ->
      (* Because the values and types of variables in one cube can refer to other variables in the same cube, we need to be given the readback of the binding at the end of the original context (see Readback.readback_entry). *)
      (mode, ax, bb, modality, dom, n) readback_entry ->
      (* But we are building the degenerating environment as we go, so we don't have the extended version of that yet. *)
      (mode, l, b) env ->
      (kn, dom Binding.t) CubeOf.t * (kn, (dom, kinetic) lazy_eval) CubeOf.t =
   fun i k l k_n filter vars (Readback_entry (plus, _, readbacks)) env ->
    let kn = D.plus_out k k_n in
    let modality = Modality.filter_modality filter in
    let j = ref 0 in
    let xstbl = Hashtbl.create 20 in
    let newxs =
      CubeOf.build kn
        {
          build =
            (fun fab ->
              let (SFace_of_plus (_, _, fb)) = sface_of_plus k_n fab in
              match CubeOf.find readbacks fb with
              (* A degenerated version of a missing face is missing (see Value.Binding). *)
              | Missing e -> Binding.missing e
              | Known b ->
                  (* At each step we need to re-build a partially extended environment containing the values for smaller faces that we have already evaluated, in order to evaluate the term for this face. *)
                  let prev_vals =
                    CubeOf.build kn
                      {
                        build =
                          (fun fab' ->
                            match Hashtbl.find_opt xstbl (SFace_of fab') with
                            | Some x -> ready (Val x.tm)
                            | None ->
                                defer (fun () ->
                                    fatal (Anomaly "variable out of scope in degenerate_binding")));
                      } in
                  let env : (mode, l, bb) env =
                    match vars with
                    | Vars -> Ext { env; plus = k_n; values = `Lazy prev_vals; filter }
                    | Alias -> env in
                  let lenv = lock_env env plus in
                  let (SFace_of_plus (_, fa, fb)) = sface_of_plus k_n fab in
                  let alenv =
                    act_env lenv
                      (opt_op_of_opt_sface
                         (comp_opt_sface (Modality.sface_of_filter l filter) (opt_of_sface fa)))
                  in
                  let m = dom_sface fb in
                  let ty =
                    inst (Norm.eval_term alenv b.ty)
                      (TubeOf.build D.zero
                         (D.zero_plus (dom_sface fa))
                         {
                           build =
                             (fun fc ->
                               let (Plus l_m) = D.plus m in
                               Hashtbl.find xstbl
                                 (SFace_of
                                    (sface_plus_sface
                                       (comp_sface fa (sface_of_tface fc))
                                       k_n l_m fb)));
                         }) in
                  let tm, level =
                    match (b.tm, vars) with
                    | None, Alias -> fatal (Anomaly "alias without a value")
                    | None, Vars ->
                        let level = (i, !j) in
                        (var modality level ty, Some level)
                    | Some tm, _ -> (Norm.eval_term alenv tm, None) in
                  j := !j + 1;
                  let v = { tm; ty = Lazy.from_val ty } in
                  Hashtbl.add xstbl (SFace_of fab) v;
                  (* If the face is shown by a face of an invisible cube (see Value.Binding), its degenerated version is shown by the corresponding face of the degenerated invisible cube. *)
                  let shown_by =
                    Option.map
                      (fun (id, Any_sface s) ->
                        let (Plus k_p) = D.plus (cod_sface s) in
                        let (Plus d_q) = D.plus (dom_sface s) in
                        (id, Any_sface (sface_plus_sface fa k_p d_q s)))
                      b.shown_by in
                  Binding.make ?shown_by level v);
        } in
    (* The values are lazy, so that those of missing faces are never forced. *)
    (newxs, env_entry newxs)

  type (_, _, _, _) degctx =
    | Degctx :
        ('k, 'b, 'kb, 'mode) plusmap * ('mode, 'a, 'kb) t * ('mode, 'k, 'b) env
        -> ('mode, 'a, 'b, 'k) degctx

  (* TODO: Short-circuit if k=0. *)
  let rec degenerate : type mode a b l. (mode, a, b) t -> l D.t -> (mode, a, b, l) degctx =
   fun ctx l ->
    match ctx with
    | Emp mode ->
        Degctx
          ( Suc (Zero (Eq Unit), Inject (Plus_proj mode), Suc (Zero, Proj mode)),
            Emp mode,
            Emp (mode, l) )
    | Snoc (ctx', entry, ax) -> (
        let (Degctx (kb, newctx', env)) = degenerate ctx' l in
        let mn = Ctx.dim_entry entry in
        let modality = Ctx.modality_entry entry in
        let readbacks = readback_entry ctx' entry ax in
        let (Has_filter filter_k_l) = Modality.filter modality l in
        let k = Modality.filtered l filter_k_l in
        let (Plus k_mn) = D.plus mn in
        let bindings, newval =
          degenerate_binding (length newctx') k l k_mn filter_k_l entry.vars readbacks env in
        let vis : _ Ctx_entry.visibility =
          match entry.vis with
          | Vis { hasfields = Has_fields; _ } ->
              fatal (Anomaly "attempt to degenerate a context containing illusory variables")
          | Vis { dim; plusdim; names; hasfields = No_fields; fields; fplus } ->
              let (Plus km) = D.plus dim in
              let plusdim = D.plus_assocl km plusdim k_mn in
              Vis { dim = D.plus_out k km; plusdim; names; hasfields = No_fields; fields; fplus }
          | Invis i -> Invis i in
        match entry.vars with
        (* A cube of variables extends both the degenerated context and its environment by a degenerated cube of variables. *)
        | Vars ->
            Degctx
              ( Suc
                  ( kb,
                    Inject (Plus_dim (k_mn, modality, filter_k_l)),
                    Suc (Zero, Dim (D.plus_out k k_mn, modality)) ),
                Snoc (newctx', { bindings; modality; vis; vars = Vars }, ax),
                Ext { env; plus = k_mn; filter = filter_k_l; values = `Lazy newval } )
        (* An alias is degenerated like a cube of variables, but it doesn't extend the context or the environment. *)
        | Alias -> Degctx (kb, Snoc (newctx', { bindings; modality; vis; vars = Alias }, ax), env))
    | Weaken (ctx, code) ->
        let (Degctx (kb, newctx, env)) = degenerate ctx l in
        Degctx (kb, Weaken (newctx, code), env)
    | Lock (ctx, lock) ->
        let (Degctx (kb, newctx, env)) = degenerate ctx l in
        Degctx
          ( Suc (kb, Inject (Plus_lock lock), Suc (Zero, Lock lock)),
            Lock (newctx, lock),
            Lock (env, lock) )
end

(* The degctx type and its forward-reference hook live in Readback (opened above), because the display code that consumes a degenerated context lives there. *)
let degctx : type mode a b k. (mode, a, b) Ctx.t -> k D.t -> (mode, a, b, k) degctx =
 fun (Permute { perm; ctx; level; _ }) k ->
  let (Degctx (kb, newctx, env)) = Ordered.degenerate ctx k in
  Degctx (kb, Permute { perm; level; ctx = newctx }, env)

let () = set_degctx { degctx }
