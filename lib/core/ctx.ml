(* This module should not be opened, but used qualified *)

open Util
open Modal
open Tbwd
open Dim
open Tctx
open Reporter
open Term
open Value

(* To first approximation, a context is a list of variables, each of which has a value that is a normal form.  Often the "value" of a variable will just be ITSELF, represented by a De Bruijn LEVEL, together of course with its type.  This can then appear in the types of later variables.  In particular, the LENGTH of this context, which is its type parameter as a type-level nat, is the current De Bruijn LEVEL for new variables to be added.

   We can look up the INDEX of a TERM VARIABLE into this Bwv to get its type.  This operation is statically guaranteed to succeed, since all De Bruijn indices are intrinsically well-scoped.

   We can also look up the LEVEL of a VALUE VARIABLE to find its corresponding term-variable index (and we do this during readback).  However, this operation is not statically guaranteed to succeed.  Indeed, in some cases it we intend for it to fail, e.g. during an occurs-check.  To enable this operation, we separately store for each index variable its corresponding level, if any, in addition to its value.  (If it is let-bound to a value, then it has no associated level variable.) *)

(* To second approximation, a "context" is actually a WEAKENING SUBSTITUTION from one De Bruijn INDEX context to another.  The index variables that arise from parsing are counted based on the number of textually in-scope variables, but internally there may be variables other than these, for instance if a pattern binds some arguments implicitly.  Thus, an element of (a, b) Ctx.t is actually a length-b context in which only a of the variables are "visible".  We then use b for counting the next De Bruijn LEVEL to create, and for De Bruijn INDICES IN CHECKED TERMS, as well as for readback.  However, since the user can only refer to a of the variables, and the parser doesn't know about invisible variables (they are determined by semantic considerations, e.g. implicit arguments of constructors in match patterns), we use a for De Bruijn INDICES IN RAW TERMS.  This means the index of a variable can change when it is typechecked, but our intrinsically well-scoped indices manage this issue smoothly, ensuring that the correct kind of index is always used in the correct place. *)

(* To third approximation, a context is not a flat list of variables, but a list of "cubes" of variables.  Frequently when introducing variables, we introduce a whole cube of them (e.g. when abstracting into a higher-dimensional pi-type, or pattern-matching against a higher-dimensional datatype), and we avoid "linearizing" these variables as much as possible.  Thus, index variables are not just a (well-scoped) natural number, but are paired with a dimension and a strict face of that dimension, and variables are stored in cubes.

   More precisely, the RAW parameter 'a is a simple type-level natural number, since the parser can't tell what dimensions things have, and a raw index variable is paired with a face of an arbitrary dimension corresponding to how the user used it.  However, the CHECKED parameter 'b is actually a type-level list of dimensions (an "hctx"), and a checked index variable is paired with a face *of the corresponding dimension*.  For level variables we use a pair of integers: one for the position in the context, and the other that counts through the variables in each cube.  (Since levels are only ever compared for equality, the ordering of the latter numbers doesn't matter.) *)

(* To fourth approximation, a context (qua substitution) can also incorporate a permutation of the raw indices.  This is because the raw indices occur in the order that they are bound *textually*, whereas we require that the checked indices occur in a "logical" order so that the type and possible value of each variable involves only those appearing prior to it.  These can disconnect during a match, where the new variables bound as arguments of the matched constructor are last textually, but must be inserted earlier in the context to retain logical order.  We postpone this modification until later, first defining "Ordered" contexts and then adding the permutations. *)

(* Bindings, entries, and ordered contexts are defined in Value, mutually with environments, so that an environment can be the identity environment of a context. *)
module Binding = Value.Binding

(* Test whether all the variables in a cube of bindings are free (none are let-bound). *)
let all_free : type mode n. (n, mode Binding.t) CubeOf.t -> bool =
 fun b ->
  let exception Bound in
  try
    CubeOf.miter
      { it = (fun _ [ x ] -> if Option.is_none (Binding.level x) then raise_notrace Bound) }
      [ b ];
    true
  with Bound -> false

include Value.Ctx_entry

(* The display hints of an invisible entry: its name if it has one, and otherwise hints computed from the type of its top variable.  Since this only affects display, if anything goes wrong computing the type (e.g. it is a failed type) we just skip the hints (though internal errors are still reported). *)
let invis_hints : type mode n. string option -> (n, mode Binding.t) CubeOf.t -> hints =
 fun name bindings ->
  match name with
  | Some x -> { names = [ x ]; fallback = false }
  | None -> (
      match Binding.value_opt (CubeOf.find_top bindings) with
      | Some top ->
          Reporter.discard_errors ~fallback:(fun () -> no_hints) @@ fun () ->
          View.hints_of_ty (Lazy.force top.ty)
      | None -> no_hints)

let raw_entry : type dom modality mode f n b bb. (dom, modality, mode, f, n, b, bb) entry -> f N.t =
  function
  | { vis = Vis { names; fplus; _ }; _ } -> N.plus_out (NICubeOf.out N.zero names) fplus
  | { vis = Invis _; _ } -> N.zero

let modality_entry : type dom modality mode f n b bb.
    (dom, modality, mode, f, n, b, bb) entry -> (dom, modality, mode) Modality.t = function
  | { modality; _ } -> modality

let dim_entry : type dom modality mode f n b bb. (dom, modality, mode, f, n, b, bb) entry -> n D.t =
  function
  | { bindings; _ } -> CubeOf.dim bindings

let bindings_entry : type dom modality mode f n b bb.
    (dom, modality, mode, f, n, b, bb) entry -> (n, dom Binding.t) CubeOf.t = function
  | { bindings; _ } -> bindings

let variables_entry : type dom modality mode f n b bb.
    (dom, modality, mode, f, n, b, bb) entry -> n variables = function
  | { vis = Vis { dim; plusdim; names; _ }; _ } -> Variables (dim, plusdim, names)
  | { vis = Invis { name }; bindings; _ } ->
      singleton_variables (CubeOf.dim bindings) (`Anon (invis_hints name bindings))

(* Test whether a cube of bindings has a missing face (see Value.Binding), and so can't be abstracted over or applied to. *)
let any_missing : type mode n. (n, mode Binding.t) CubeOf.t -> bool =
 fun b ->
  let exception Missing in
  try
    CubeOf.miter { it = (fun _ [ x ] -> if Binding.is_missing x then raise_notrace Missing) } [ b ];
    false
  with Missing -> true

(* The variables of a context entry are annotated by a modality, but the dimension of their cube need not be filtered by that modality, since a cube of variables is just a convenient way to write a family of ordinary ones.  By contrast, the cube of variables bound by a higher-dimensional abstraction, or supplied in a higher-dimensional application, is always filtered by its modality.  Thus, an entry can only be abstracted over, or applied to, as a whole if it is also filtered.  In practice this is only done for zero-dimensional entries. *)
let filter_entry : type dom modality mode f n b bb.
    string ->
    (dom, modality, mode, f, n, b, bb) entry ->
    (dom, modality, mode, n, n) Modality.filter_dim =
 fun where { modality; bindings; _ } ->
  let n = CubeOf.dim bindings in
  let (Has_filter filter) = Modality.filter modality n in
  match D.compare (Modality.filtered n filter) n with
  | Eq -> filter
  | Neq -> fatal (Anomaly ("unfiltered cube of variables in " ^ where))

(* Given an entry containing no let-bound variables, produce an "app" that says how to apply a function to its cube of (free) variables. *)
let app_entry : type hmode dom modality mode f n b bb any.
    (hmode, mode, any, live, kinetic) apps ->
    (dom, modality, mode, f, n, b, bb) entry ->
    (hmode, mode, noninst, live, kinetic) apps =
 fun apps ({ bindings; _ } as entry) ->
  if all_free bindings then
    let n = CubeOf.dim bindings in
    Snoc
      ( apps,
        Arg
          ( filter_entry "Ctx.apps" entry,
            CubeOf.mmap { map = (fun _ [ x ] -> Binding.value x) } [ bindings ],
            ins_zero n ) )
  else if any_missing bindings then fatal (Anomaly "partial cube of variables in Ctx.apps")
  else fatal (Anomaly "let-bound variable in Ctx.apps")

module Ordered = struct
  include Ordered_ctx

  let vis : type dom modality mode a b f af m n mn.
      (mode, a, b) t ->
      (dom, modality, mode) Modality.t ->
      m D.t ->
      (m, n, mn) D.plus ->
      (N.zero, n, binder_name, f) NICubeOf.t ->
      (mn, dom Binding.t) CubeOf.t ->
      (a, f, af) N.plus ->
      (mode, af, (b, (modality, mn) dim_entry) snoc) t =
   fun ctx modality dim plusdim names bindings af ->
    Snoc
      ( ctx,
        {
          modality;
          bindings;
          vis = Vis { dim; plusdim; names; hasfields = No_fields; fields = Emp; fplus = Zero };
          vars = Vars;
        },
        af )

  (* An alias is like a visible entry, but it doesn't extend the checked context, and its bindings must all be let-bound. *)
  let alias : type dom modality mode a b f af m n mn.
      (mode, a, b) t ->
      (dom, modality, mode) Modality.t ->
      m D.t ->
      (m, n, mn) D.plus ->
      (N.zero, n, binder_name, f) NICubeOf.t ->
      (mn, dom Binding.t) CubeOf.t ->
      (a, f, af) N.plus ->
      (mode, af, b) t =
   fun ctx modality dim plusdim names bindings af ->
    Snoc
      ( ctx,
        {
          modality;
          bindings;
          vis = Vis { dim; plusdim; names; hasfields = No_fields; fields = Emp; fplus = Zero };
          vars = Alias;
        },
        af )

  let cube_vis : type dom modality mode a b n.
      (mode, a, b) t ->
      (dom, modality, mode) Modality.t ->
      string option ->
      (n, dom Binding.t) CubeOf.t ->
      (mode, a N.suc, (b, (modality, n) dim_entry) snoc) t =
   fun ctx modality x vars ->
    let m = CubeOf.dim vars in
    vis ctx modality m (D.plus_zero m)
      (NICubeOf.singleton (binder_name_of_option x))
      vars (Suc Zero)

  let vis_fields : type mode a b f1 f2 f af n fldty.
      (mode, a, b) t ->
      (N.zero, n, binder_name, f1) NICubeOf.t ->
      (n, mode Binding.t) CubeOf.t ->
      (D.zero Field.t * string * fldty, f2) Bwv.t ->
      (f1, f2, f) N.plus ->
      (a, f, af) N.plus ->
      (mode, af, (b, (mode id, n) dim_entry) snoc) t =
   fun ctx names bindings fields fplus af ->
    let plusdim = D.zero_plus (CubeOf.dim bindings) in
    let modality = Modality.id (mode ctx) in
    Snoc
      ( ctx,
        {
          modality;
          bindings;
          vis = Vis { dim = D.zero; plusdim; names; hasfields = Has_fields; fields; fplus };
          vars = Vars;
        },
        af )

  let invis : type dom modality mode a b n.
      ?name:string ->
      (mode, a, b) t ->
      (dom, modality, mode) Modality.t ->
      (n, dom Binding.t) CubeOf.t ->
      (mode, a, (b, (modality, n) dim_entry) snoc) t =
   fun ?name ctx modality bindings ->
    Snoc (ctx, { bindings; modality; vis = Invis { name }; vars = Vars }, Zero)

  let rec raw_length : type mode a b. (mode, a, b) t -> a N.t = function
    | Emp _ -> N.zero
    | Snoc (ctx, _, ax) -> N.plus_out (raw_length ctx) ax
    | Lock (ctx, _) -> raw_length ctx
    | Weaken (ctx, _) -> N.suc (raw_length ctx)

  let rec length : type mode a b. (mode, a, b) t -> int = function
    | Emp _ -> 0
    | Snoc (ctx, { vars = Vars; _ }, _) -> length ctx + 1
    | Snoc (ctx, { vars = Alias; _ }, _) -> length ctx
    | Lock (ctx, _) -> length ctx
    | Weaken (ctx, _) -> length ctx

  let empty : type mode. mode Mode.t -> (mode, N.zero, mode emp) t = fun mode -> Emp mode

  let rec total_locks : type mode a b. (mode, a, b) t -> mode Modality.tgt_wrapped = function
    | Emp mode -> Wrap (Modality.id mode)
    | Snoc (ctx, _, _) -> total_locks ctx
    | Weaken (ctx, _) -> total_locks ctx
    | Lock (ctx, g) ->
        let (Wrap (Path (m, mode))) = total_locks ctx in
        Wrap (Path (Modality.Suc (m, g), mode))

  (* Lock a context by a given modality (which entails breaking the modality up into generators). *)

  type (_, _, _, _, _) locked =
    | Locked :
        ('b, 'cod, 'modality, 'dom, 'bm) plus_lock * ('dom, 'a, 'bm) t
        -> ('cod, 'a, 'b, 'modality, 'dom) locked

  let rec lock : type dom modality cod a b.
      (cod, a, b) t -> (dom, modality, cod) Modality.t -> (cod, a, b, modality, dom) locked =
   fun ctx mu ->
    match mu with
    | Path (Zero, mode) -> Locked (plus_no_lock mode, ctx)
    | Path (Suc (modality, mu), mode) ->
        let (Locked (bm, newctx)) = lock ctx (Path (modality, mode)) in
        Locked (plus_lock_suc bm mu, Lock (newctx, mu))

  (* The same, but given a plus_lock that determines the output shape, rather than returning it as an existential variable.  *)

  let rec lock_to : type dom modality cod a b bm.
      (cod, a, b) t ->
      (dom, modality, cod) Modality.t ->
      (b, cod, modality, dom, bm) plus_lock ->
      (dom, a, bm) t =
   fun ctx mu (Plus_lock (l, al)) ->
    match mu with
    | Path (Zero, _) ->
        let (Zero _) = l in
        let Zero = al in
        ctx
    | Path (Suc (modality, mu), mode) ->
        let (Suc (l, Inject (Lock_lock mu2), Suc (Zero, Lock _))) = l in
        let (Suc (al, Lock mu3)) = al in
        let Eq = Modality.Gen.tgt_uniq mu mu2 in
        let Eq = Modality.Gen.tgt_uniq mu mu3 in
        let newctx = lock_to ctx (Path (modality, mode)) (Plus_lock (l, al)) in
        Lock (newctx, mu)

  let rec apps : type mode a b. (mode, a, b) t -> (mode, mode, noninst, live, kinetic) apps =
    function
    | Emp _ -> Emp
    | Snoc (ctx, ({ vars = Vars; _ } as e), _) -> app_entry (apps ctx) e
    (* An alias contributes no checked variables. *)
    | Snoc (ctx, { vars = Alias; _ }, _) -> apps ctx
    | Weaken (ctx, _) -> apps ctx
    | Lock _ -> fatal (Anomaly "context lock in Ctx.apps")

  (* When looking up a raw variable, we return either an ordinary value variable or an illusory field-access variable.  We also return its modal annotation, and the composite of all the locks to its right.  (These will later be forced to agree, but in the intermediate recursive calls to lookup they may not.) *)
  type (_, _, _) lookup =
    | Lookup : {
        result : [ `Var of level option * ('k, 'n) sface | `Field of 'field ];
        value : 'dom normal;
        (* Whether the value of this (let-bound) variable contains occurrences of currently-being-defined constants (see Positivity); free variables are always clean. *)
        dirt : Positivity.recursion;
        insert : ('a, 'modality, 'n, 'an) insert;
        modality : ('dom, 'modality, 'cod) Modality.t;
        plus : ('an, 'cod, 'm, 'mode, 'anm) plus_with_locks;
      }
        -> ('mode, 'anm, 'field) lookup

  (* A raw variable can also be an alias, which has no checked variable but only a value.  In this case we return its value, which lives in the context 'b at the position of the alias locked by its modality, and all the context entries and locks to its right. *)
  type (_, _, _) looked_up =
    | Found : ('mode, 'b, 'field) lookup -> ('mode, 'b, 'field) looked_up
    | Aliased : {
        value : 'dom normal;
        dirt : Positivity.recursion;
        modality : ('dom, 'modality, 'cod) Modality.t;
        plus : ('b, 'cod, 'm, 'mode, 'bm) plus_with_locks;
      }
        -> ('mode, 'bm, 'field) looked_up

  let pop_lookup : type dom modality mode b n field.
      n D.t ->
      (dom, modality, mode) Modality.t ->
      (mode, b, field) lookup ->
      (mode, (b, (modality, n) dim_entry) snoc, field) lookup =
   fun n modality -> function
    | Lookup v -> (
        match v.plus with
        | Plus_with_locks (Suc _, _) ->
            Lookup { v with plus = plus_with_locks_dim v.plus n modality }
        | Plus_with_locks (Zero, _) ->
            Lookup
              { v with insert = Later v.insert; plus = plus_with_no_locks (Modality.tgt modality) })

  let lock_lookup : type dom modality mode b field.
      (dom, modality, mode) Modality.gen ->
      (mode, b, field) lookup ->
      (dom, (b, modality lock_entry) snoc, field) lookup =
   fun mu (Lookup v) -> Lookup { v with plus = plus_with_locks_lock v.plus mu }

  (* Pass a lookup result outwards past an entry, which adds a checked cube of variables unless it is an alias. *)
  let pop_looked_up : type dom modality mode b newb f n field.
      (dom, modality, mode, f, n, b, newb) entry ->
      (mode, b, field) looked_up ->
      (mode, newb, field) looked_up =
   fun { vars; modality; bindings; _ } found ->
    let n = CubeOf.dim bindings in
    match (vars, found) with
    | Alias, _ -> found
    | Vars, Found v -> Found (pop_lookup n modality v)
    | Vars, Aliased v -> Aliased { v with plus = plus_with_locks_dim v.plus n modality }

  let lock_looked_up : type dom modality mode b field.
      (dom, modality, mode) Modality.gen ->
      (mode, b, field) looked_up ->
      (dom, (b, modality lock_entry) snoc, field) looked_up =
   fun mu -> function
    | Found v -> Found (lock_lookup mu v)
    | Aliased v -> Aliased { v with plus = plus_with_locks_lock v.plus mu }

  (* Find the face of a cube of visible variables named by a raw index, if it is in that cube, or else the remaining raw index. *)
  type (_, _) find_in_cube =
    | Found_face : ('k, 'mn) sface -> ('a, 'mn) find_in_cube
    | Not_found : 'a Raw.index -> ('a, 'mn) find_in_cube

  let find_in_cube : type a f af m n mn.
      m D.t ->
      (m, n, mn) D.plus ->
      (N.zero, n, binder_name, f) NICubeOf.t ->
      (a, f, af) N.plus ->
      af Raw.index ->
      (a, mn) find_in_cube =
   fun dim plusdim vars pf k ->
    match N.index_in_plus pf (fst k) with
    | Right i -> (
        let module Lookup = struct
          (* When we look up a visible variable in a context, we find the level (if any), the value, and the corresponding possibly-invisible variable.  To do this we have to iterate through each cube of variables from right-to-left as we decrement the raw index looking for the corresponding face.  So we need an auxiliary type family to keep track of where we are in that iteration and what result type we're expecting. *)
          type 'right t =
            | Unfound : (N.zero, 'right, 'rest) N.plus * 'rest N.index -> 'right t
            | Found : ('l, n) sface -> 'right t
        end in
        let module Fold = NICubeOf.Traverse (Lookup) in
        (* This function is called on every step of that iteration through a cube.  It appears that we have to define it with an explicit type signature in order for it to end up sufficiently polymorphic. *)
        let lookup_folder : type left l.
            (l, n) sface ->
            (left, l, binder_name) NFamOf.t ->
            left N.suc Lookup.t ->
            left Lookup.t * (left, l, unit) NFamOf.t =
         fun fb (NFamOf _) acc ->
          match acc with
          | Found fa -> (Found fa, NFamOf ())
          | Unfound (Suc p, Pop k) -> (Unfound (p, k), NFamOf ())
          | Unfound (_, Top) -> (Found fb, NFamOf ()) in
        match
          Fold.fold_map_right
            { foldmap = (fun fb -> lookup_folder fb) }
            vars
            (Unfound (N.zero_plus (NICubeOf.out N.zero vars), i))
        with
        | Unfound (Zero, _), _ -> fatal (Anomaly "variable not found in cube")
        | Found fb, _ ->
            (* Once we find the face in the cube of visible variables, we add it to the face specified by the user for a cube variable, if any. *)
            let (SFace_of fa) =
              match snd k with
              | None -> SFace_of (id_sface dim)
              | Some str -> (
                  match sface_of_string dim str with
                  | None -> fatal (Invalid_variable_face (dim, str))
                  | Some fa -> fa) in
            let (Plus kl) = D.plus (dom_sface fb) in
            Found_face (sface_plus_sface fa plusdim kl fb))
    | Left j -> Not_found (j, snd k)

  (* The lookup function iterates through entries. *)
  let rec lookup : type mode a b.
      (mode, a, b) t -> a Raw.index -> (mode, b, level * D.zero Field.t) looked_up =
   fun ctx k ->
    match (ctx, k) with
    | Emp _, _ -> .
    | Snoc (ctx, e, pf), _ -> lookup_entry ctx e pf k
    | Lock (ctx, mu), _ -> lock_looked_up mu (lookup ctx k)
    (* A weakening entry doesn't change the checked context.  If the raw index is the added (dataless) variable, we raise the stored fatal error; otherwise we skip past it. *)
    | Weaken (ctx, code), _ -> (
        match fst k with
        | Top -> fatal code
        | Pop j -> lookup ctx (j, snd k))

  (* For each entry, we iterate through the list of fields or the cube of names, as appropriate. *)
  and lookup_entry : type dom modality mode a b newb f af mn.
      (mode, a, b) t ->
      (dom, modality, mode, f, mn, b, newb) entry ->
      (a, f, af) N.plus ->
      af Raw.index ->
      (mode, newb, level * D.zero Field.t) looked_up =
   fun ctx ({ bindings; modality; vis; vars } as e) pf k ->
    match vis with
    | Vis
        (type m n f1 f2 c cm fldty)
        ({ dim; plusdim; names; hasfields = _; fields; fplus } :
          (dom, modality, mode, c, cm, m, n, mn, f1, f2, f, fldty) vis_data) -> (
        let (Plus pf1) = N.plus (NICubeOf.out N.zero names) in
        let pf12 = N.plus_assocl pf1 fplus pf in
        match N.index_in_plus pf12 (fst k) with
        | Right i -> (
            (* Only a cube of variables can have field variables. *)
            match vars with
            | Vars -> (
                let b = CubeOf.find_top bindings in
                match Binding.level b with
                | Some level ->
                    let x, _, _ = Bwv.nth i fields in
                    Found
                      (Lookup
                         {
                           result = `Field (level, x);
                           value = Binding.value b;
                           dirt = Binding.dirt b;
                           insert = Now;
                           modality;
                           plus = plus_with_no_locks (mode ctx);
                         })
                | None -> fatal (Anomaly "missing level in field view"))
            | Alias -> fatal (Anomaly "field view in an alias"))
        | Left i -> (
            match find_in_cube dim plusdim names pf1 (i, snd k) with
            | Not_found j -> pop_looked_up e (lookup ctx j)
            | Found_face fab -> (
                let x = CubeOf.find bindings fab in
                match vars with
                | Vars ->
                    Found
                      (Lookup
                         {
                           result = `Var (Binding.level x, fab);
                           modality;
                           value = Binding.value x;
                           dirt = Binding.dirt x;
                           insert = Now;
                           plus = plus_with_no_locks (Modality.tgt modality);
                         })
                (* The variables of an alias have only values. *)
                | Alias ->
                    Aliased
                      {
                        value = Binding.value x;
                        dirt = Binding.dirt x;
                        modality;
                        plus = plus_with_no_locks (Modality.tgt modality);
                      })))
    (* By definition, an invisible entry can't be looked up into, and doesn't increment the raw indices. *)
    | Invis _ ->
        let Zero = pf in
        pop_looked_up e (lookup ctx k)

  (* Look up a De Bruijn level in a context and find the corresponding possibly-invisible index, if one exists. *)
  let rec find_level : type mode a b. (mode, a, b) t -> level -> (mode, b, Empty.t) lookup option =
   fun ctx i ->
    match ctx with
    | Emp _ -> None
    | Snoc (ctx, { bindings; modality; vars = Vars; _ }, _) ->
        find_level_in_cube ctx bindings modality i
    (* An alias has no checked variables to find. *)
    | Snoc (ctx, { vars = Alias; _ }, _) -> find_level ctx i
    | Lock (ctx, mu) -> Option.map (lock_lookup mu) (find_level ctx i)
    | Weaken (ctx, _) -> find_level ctx i

  and find_level_in_cube : type dom modality mode a b n.
      (mode, a, b) t ->
      (n, dom Binding.t) CubeOf.t ->
      (dom, modality, mode) Modality.t ->
      level ->
      (mode, (b, (modality, n) dim_entry) snoc, Empty.t) lookup option =
   fun ctx vars modality i ->
    let result = ref None in
    CubeOf.miter
      {
        it =
          (fun fa [ x ] ->
            if Binding.level x = Some i then
              result :=
                Some
                  (Lookup
                     {
                       insert = Now;
                       result = `Var (Some i, fa);
                       value = Binding.value x;
                       dirt = Binding.dirt x;
                       modality;
                       plus = plus_with_no_locks (Modality.tgt modality);
                     }));
      }
      [ vars ];
    match !result with
    | Some v -> Some v
    | None -> Option.map (pop_lookup (CubeOf.dim vars) modality) (find_level ctx i)

  (* Whether a De Bruijn level is that of a variable whose fields are visible as field variables (see vis_fields), such as the self-variable of a record type declared with field-variable syntax.  Such a variable has no name of its own for display, only its fields do. *)
  let rec level_has_fields : type mode a b. (mode, a, b) t -> level -> bool =
   fun ctx i ->
    match ctx with
    | Emp _ -> false
    | Snoc (ctx, { bindings; vis; vars = Vars; _ }, _) -> (
        let here = ref false in
        CubeOf.miter
          { it = (fun _ [ x ] -> if Binding.level x = Some i then here := true) }
          [ bindings ];
        match (!here, vis) with
        | true, Vis { hasfields = Has_fields; _ } -> true
        | true, _ -> false
        | false, _ -> level_has_fields ctx i)
    | Snoc (ctx, { vars = Alias; _ }, _) -> level_has_fields ctx i
    | Lock (ctx, _) -> level_has_fields ctx i
    | Weaken (ctx, _) -> level_has_fields ctx i

  (* The name of the visible cube of variables containing a given level, if any, for display. *)
  let rec name_of_level : type mode a b. (mode, a, b) t -> level -> string option =
   fun ctx i ->
    match ctx with
    | Emp _ -> None
    | Snoc (ctx, { bindings; vis; vars = Vars; _ }, _) -> (
        let here = ref false in
        CubeOf.miter
          { it = (fun _ [ x ] -> if Binding.level x = Some i then here := true) }
          [ bindings ];
        match (!here, vis) with
        | true, Vis { names; _ } -> (
            match NICubeOf.find_top names with
            | `Named x -> Some x
            | `Anon _ -> None)
        | true, Invis { name } -> name
        | false, _ -> name_of_level ctx i)
    | Snoc (ctx, { vars = Alias; _ }, _) -> name_of_level ctx i
    | Lock (ctx, _) -> name_of_level ctx i
    | Weaken (ctx, _) -> name_of_level ctx i

  (* The bindings of the cube of variables containing a free variable with a given level, together with the face of that cube that it is, if the cube's variables live at a given mode. *)
  type _ cube_of_level =
    | Cube_of_level : ('n, 'dmode Binding.t) CubeOf.t * ('k, 'n) sface -> 'dmode cube_of_level

  let rec cube_of_level : type mode dmode a b.
      (mode, a, b) t -> dmode Mode.t -> level -> dmode cube_of_level option =
   fun ctx dmode i ->
    match ctx with
    | Emp _ -> None
    | Snoc (ctx, { bindings; modality; vars = Vars; _ }, _) -> (
        let here = ref None in
        CubeOf.miter
          { it = (fun fa [ x ] -> if Binding.level x = Some i then here := Some (SFace_of fa)) }
          [ bindings ];
        match !here with
        | Some (SFace_of fa) -> (
            match Mode.compare (Modality.src modality) dmode with
            | Eq -> Some (Cube_of_level (bindings, fa))
            | Neq -> None)
        | None -> cube_of_level ctx dmode i)
    | Snoc (ctx, { vars = Alias; _ }, _) -> cube_of_level ctx dmode i
    | Lock (ctx, _) -> cube_of_level ctx dmode i
    | Weaken (ctx, _) -> cube_of_level ctx dmode i

  (* Replace the bindings of some free variables, at a given mode, by given ones, keeping everything else.  The result is not a well-formed context in general, since the new bindings needn't be the variables they replace: it is only for evaluating terms in, to substitute values for those variables. *)
  let rec replace_bindings : type mode dmode a b.
      (mode, a, b) t -> dmode Mode.t -> (level, dmode Binding.t) Hashtbl.t -> (mode, a, b) t =
   fun ctx dmode tbl ->
    match ctx with
    | Emp _ -> ctx
    | Snoc (rest, e, ax) -> (
        let rest = replace_bindings rest dmode tbl in
        match Mode.compare (Modality.src e.modality) dmode with
        | Eq ->
            let bindings =
              CubeOf.mmap
                {
                  map =
                    (fun _ [ b ] ->
                      match Binding.level b with
                      | Some i -> Option.value (Hashtbl.find_opt tbl i) ~default:b
                      | None -> b);
                }
                [ e.bindings ] in
            Snoc (rest, { e with bindings }, ax)
        | Neq -> Snoc (rest, e, ax))
    | Lock (rest, mu) -> Lock (replace_bindings rest dmode tbl, mu)
    | Weaken (rest, code) -> Weaken (replace_bindings rest dmode tbl, code)

  (* Every context has an underlying environment that substitutes each (level) variable for itself (index).  This environment ALWAYS HAS DIMENSION ZERO, and therefore in particular the variables don't need to come with any boundaries.  It is represented by the context itself (see Value.env), so computing it takes constant time. *)
  let env : type mode a b. (mode, a, b) t -> (mode, D.zero, b) env = fun ctx -> Ctx ctx

  (* Extend a context by one new variable, without a value but with an assigned type. *)
  let ext : type dom modality mode a b.
      (mode, a, b) t ->
      (dom, modality, mode) Modality.t ->
      string option ->
      (dom, kinetic) value ->
      (mode, a N.suc, (b, (modality, D.zero) dim_entry) snoc) t * dom Binding.t =
   fun ctx modality x ty ->
    let n = length ctx in
    let b = Binding.make (Some (n, 0)) { tm = var modality (n, 0) ty; ty = Lazy.from_val ty } in
    (cube_vis ctx modality x (CubeOf.singleton b), b)

  (* Extend a context by one new variable with an assigned value.  The optional ?dirt records whether that value contains occurrences of currently-being-defined constants. *)
  let ext_let : type dom modality mode a b.
      ?dirt:Positivity.recursion ->
      (mode, a, b) t ->
      (dom, modality, mode) Modality.t ->
      string option ->
      dom normal ->
      (mode, a N.suc, (b, (modality, D.zero) dim_entry) snoc) t * dom Binding.t =
   fun ?dirt ctx modality x v ->
    let b = Binding.make ?dirt None v in
    (cube_vis ctx modality x (CubeOf.singleton b), b)

  (* Remove the last entry in a context.  Only works if that last entry is a fully-cube variable with no fields.  We also return the dimension and modality of that entry. *)
  type ('mode, _, _) pop =
    | Pop :
        ('mode, 'a, 'b) t
        * ('a N.suc, 'asuc) Eq.t
        * (('b, ('modality, 'n) dim_entry) snoc, 'bn) Eq.t
        * 'n D.t
        * ('dom, 'modality, 'mode) Modality.t
        -> ('mode, 'asuc, 'bn) pop

  let pop : type mode a b. (mode, a, b) t -> (mode, a, b) pop option = function
    | Snoc (ctx, ({ vars = Vars; _ } as entry), Suc Zero) ->
        Some (Pop (ctx, Eq, Eq, dim_entry entry, modality_entry entry))
    | _ -> None

  type (_, _) remove_top = Removed : ('mode, 'a, 'b) t -> ('mode, 'b) remove_top

  let rec remove_top : type mode modality a k b c.
      (mode, c, b) t -> (a, modality, k, b) insert -> (mode, a) remove_top =
   fun ctx v ->
    match (ctx, v) with
    | Snoc (ctx, { vars = Vars; _ }, _), Now -> Removed ctx
    | Snoc (ctx, ({ vars = Vars; _ } as e), ax), Later v ->
        let (Removed ctx) = remove_top ctx v in
        let (Plus bx) = N.plus (N.plus_right ax) in
        Removed (Snoc (ctx, { e with vars = Vars }, bx))
    | Snoc (ctx, ({ vars = Alias; _ } as e), ax), _ ->
        let (Removed ctx) = remove_top ctx v in
        let (Plus bx) = N.plus (N.plus_right ax) in
        Removed (Snoc (ctx, { e with vars = Alias }, bx))
    | Weaken (ctx, _), _ ->
        let (Removed ctx) = remove_top ctx v in
        Removed ctx
    | Lock (_, _), _ | Emp _, _ -> .

  (* Generate a case tree consisting of a sequence of abstractions corresponding to the (checked) variables in a context.  The context must contain NO LET-BOUND VARIABLES, including field-access variables, since abstracting over them would not be well-defined.  (In general, we couldn't just omit them, because some of the variables in a cube could be bound but not others, and cubes in the context yield cube abstractions.  However, at least when this comment was written, this function was only used for contexts consisting entirely of 0-dimensional cubes without let-bound variables.)  Likewise it must contain NO MODAL LOCKS. *)
  let rec lam : type mode a b.
      (mode, a, b) t -> (mode, b, potential) term -> (mode, mode emp, potential) term =
   fun ctx tree ->
    match ctx with
    | Emp _ -> tree
    | Weaken (ctx, _) -> lam ctx tree
    | Lock _ -> fatal (Anomaly "context lock in Ctx.lam")
    | Snoc (ctx, { vars = Alias; _ }, _) -> lam ctx tree
    | Snoc
        ( ctx,
          ({ bindings; vis = Vis { dim; plusdim; names; fplus = Zero; _ }; vars = Vars; _ } as entry),
          _ )
      when all_free bindings ->
        lam ctx
          (Lam
             ( Variables (dim, plusdim, names),
               D.plus_out dim plusdim,
               filter_entry "Ctx.lam" entry,
               tree ))
    | Snoc (ctx, ({ bindings; vis = Invis { name }; vars = Vars; _ } as entry), _)
      when all_free bindings ->
        let hints = invis_hints name bindings in
        lam ctx
          (Lam
             ( singleton_variables (CubeOf.dim bindings) (`Anon hints),
               CubeOf.dim bindings,
               filter_entry "Ctx.lam" entry,
               tree ))
    | Snoc (_, { bindings; _ }, _) when any_missing bindings ->
        fatal (Anomaly "partial cube of variables in Ctx.lam")
    | _ -> fatal (Anomaly "let-bound variable in Ctx.lam")

  (* Replace the names of the variables in a context by given ones, for display.  Field variables keep their names, and hidden and invisible variables have none to replace. *)
  let rec rename : type mode a b. (mode, a, b) t -> (string option, a) Bwv.t -> (mode, a, b) t =
   fun ctx xs ->
    match ctx with
    | Emp _ -> ctx
    | Lock (ctx, lock) -> Lock (rename ctx xs, lock)
    | Weaken (ctx, code) ->
        let (Snoc (xs, _)) = xs in
        Weaken (rename ctx xs, code)
    | Snoc (ctx, entry, af) -> (
        let xs, ys = Bwv.unappend af xs in
        let ctx = rename ctx xs in
        match entry.vis with
        | Invis _ -> Snoc (ctx, entry, af)
        | Vis v ->
            let ys, _ = Bwv.unappend v.fplus ys in
            Snoc (ctx, { entry with vis = Vis { v with names = merge_names v.names ys } }, af))

  (* Delete some level variables from a context by making their bindings into "unknown".  This will cause readback to raise No_such_level if it encounters one of those variables, which can then be trapped as an occurs-check. *)
  let rec forget_levels : type mode a b. (mode, a, b) t -> (level -> bool) -> (mode, a, b) t =
   fun ctx forget ->
    let forget_bindings : type mode n. (n, mode Binding.t) CubeOf.t -> (n, mode Binding.t) CubeOf.t
        =
     fun bindings ->
      CubeOf.mmap
        {
          map =
            (fun _ [ b ] ->
              match Binding.level b with
              | Some x when forget x -> Binding.unknown ()
              | _ -> b);
        }
        [ bindings ] in
    match ctx with
    | Emp mode -> Emp mode
    | Lock (ctx, lock) -> Lock (forget_levels ctx forget, lock)
    | Weaken (ctx, code) -> Weaken (forget_levels ctx forget, code)
    | Snoc (ctx, e, af) ->
        Snoc (forget_levels ctx forget, { e with bindings = forget_bindings e.bindings }, af)

  (* Weaken the raw length by any specified amount. *)
  let rec weaken : type mode a x ax b.
      (mode, a, b) t -> Code.t -> (a, x, ax) N.plus -> (mode, ax, b) t =
   fun ctx code -> function
    | Zero -> ctx
    | Suc ax ->
        let ctx = weaken ctx code ax in
        Weaken (ctx, code)

  (* Peel off enough locks to make up a supplied modality, along with any entries between them. *)

  type (_, _, _, _) remove_lock =
    | Remove_lock :
        ('cod, 'a, 'b) t * ('b, 'cod, 'modality, 'mode, 'bc) plus_with_locks
        -> ('cod, 'modality, 'mode, 'bc) remove_lock

  let rec remove_lock : type mode modality cod a bc.
      (mode, a, bc) t -> (mode, modality, cod) Modality.t -> (cod, modality, mode, bc) remove_lock =
   fun ctx modality ->
    match Modality.compare_id modality with
    | Eq -> Remove_lock (ctx, plus_with_no_locks (mode ctx))
    | Neq -> (
        match ctx with
        | Emp _ -> fatal (Anomaly "Ctx.remove_lock: empty context but nonidentity lock")
        | Snoc (ctx, e, _) -> (
            let (Remove_lock (ctx, plus)) = remove_lock ctx modality in
            match e.vars with
            | Vars -> Remove_lock (ctx, plus_with_locks_dim plus (dim_entry e) (modality_entry e))
            | Alias -> Remove_lock (ctx, plus))
        | Weaken (ctx, code) ->
            (* A weakening entry isn't a lock and doesn't appear in the checked context, so we skip past it and re-add it on the way out. *)
            let (Remove_lock (ctx, plus)) = remove_lock ctx modality in
            Remove_lock (Weaken (ctx, code), plus)
        | Lock (ctx, l) -> (
            match Modality.factor modality (Modality.of_gen l) with
            | Some (Factor (modality, Suc (Zero, _))) ->
                let (Remove_lock (ctx, plus)) = remove_lock ctx modality in
                Remove_lock (ctx, plus_with_locks_lock plus l)
            | None -> fatal (Anomaly "Ctx.remove_lock: modalities don't factor")))

  (* The same, but with a supplied plus_with_locks *)

  type (_, _, _) any = Any : ('mode, 'a, 'b) t * ('a, 'x, 'ax) N.plus -> ('mode, 'ax, 'b) any

  let rec remove_locks : type cod mode modality a b bc.
      (mode, a, bc) t -> (b, cod, modality, mode, bc) plus_with_locks -> (cod, a, b) any =
   fun ctx (Plus_with_locks (comp, locks)) ->
    match (comp, locks, ctx) with
    | Zero, Zero _, _ -> Any (ctx, Zero)
    (* An alias doesn't appear in the checked context, so we remove it along with the variables, without consuming any of the plus_with_locks. *)
    | _, _, Snoc (ctx', e, ax_y) -> (
        match (e.vars, comp, locks) with
        | Alias, _, _ ->
            let (Any (ctx, a_x)) = remove_locks ctx' (Plus_with_locks (comp, locks)) in
            let (Plus x_y) = N.plus (N.plus_right ax_y) in
            Any (ctx, N.plus_assocr a_x x_y ax_y)
        | Vars, Suc (comp, Dim _), Suc (locks, Locks_dim _, _) ->
            let (Any (ctx, a_x)) = remove_locks ctx' (Plus_with_locks (comp, locks)) in
            let (Plus x_y) = N.plus (N.plus_right ax_y) in
            Any (ctx, N.plus_assocr a_x x_y ax_y)
        | Vars, Zero, Zero _ -> Any (ctx, Zero))
    | Suc (Zero, Lock g1), Suc (Zero _, Locks_lock _, _), Lock (ctx, g3) ->
        let Eq = Modality.Gen.tgt_uniq g1 g3 in
        Any (ctx, Zero)
    | Suc (comp, TEntry.Lock g1), Suc (locks, Locks_lock g2, _), Lock (ctx, g3) ->
        let Eq, Eq = (Modality.Gen.tgt_uniq g1 g2, Modality.Gen.tgt_uniq g2 g3) in
        remove_locks ctx (Plus_with_locks (comp, locks))
    (* A weakening entry doesn't appear in the checked context, so we skip past it and re-add it, absorbing its raw variable into the returned N.plus. *)
    | _, _, Weaken (ctx, code) ->
        let (Any (ctx, a_x)) = remove_locks ctx (Plus_with_locks (comp, locks)) in
        Any (Weaken (ctx, code), N.suc_plus_eq_suc a_x)
    | Suc (_, Proj _), Suc (_, _, _), _ -> .

  (* Remove locks as for remove_locks, but keep the raw length, replacing the removed variables by weakenings that raise the given error. *)
  let remove_locks_weakened : type cod mode modality a b bc.
      (mode, a, bc) t -> Code.t -> (b, cod, modality, mode, bc) plus_with_locks -> (cod, a, b) t =
   fun ctx code plus ->
    let (Any (removed_ctx, raw_plus)) = remove_locks ctx plus in
    weaken removed_ctx code raw_plus

  type (_, _, _, _, _) replaced_locks =
    | Replaced :
        ('mode, 'a, 'bs) t * ('b, 'cod, 'src, 'mode, 'bs) plus_lock
        -> ('mode, 'src, 'cod, 'a, 'b) replaced_locks

  let replace_locks : type cod mode tgt src a b bt.
      (mode, a, bt) t ->
      Code.t ->
      (b, cod, tgt, mode, bt) plus_with_locks ->
      (mode, src, cod) Modality.t ->
      (mode, src, cod, a, b) replaced_locks =
   fun ctx code plus_tgt src ->
    let (Any (removed_ctx, raw_plus)) = remove_locks ctx plus_tgt in
    let (Locked (plus_src, relocked_ctx)) = lock removed_ctx src in
    let weakened_ctx = weaken relocked_ctx code raw_plus in
    Replaced (weakened_ctx, plus_src)
end

(* Now we define contexts that add a permutation of the raw indices.  We also store the next De Bruijn level (cube only, not internal face level) that may be added to the context; in most cases this equals the length of the context, but during bind_some we work temporarily with rearranged contexts containing old De Bruijn levels so it may be greater than the length.  The permutation acts only on variables, not on locks; it should only permute variables with other variables that have NO LOCKS IN BETWEEN, but we don't enforce that statically.  In particular, therefore, the mode of the permuted context is the same as the mode of its ordered version. *)

type ('mode, 'a, 'b) t =
  | Permute : {
      perm : ('a, 'i) N.permute;
      level : int;
      ctx : ('mode, 'i, 'b) Ordered.t;
    }
      -> ('mode, 'a, 'b) t

(* Nearly all the operations on ordered contexts are lifted to either ignore the permutations or add identities on the right. *)

let vis (Permute { perm; level; ctx }) modality m mn xs vars af =
  let (Plus bf) = N.plus (N.plus_right af) in
  Permute
    {
      perm = N.perm_plus perm af bf;
      level = level + 1;
      ctx = Ordered.vis ctx modality m mn xs vars bf;
    }

type (_, _) any = Any_ctx : ('mode, 'a, 'b) t -> ('mode, 'b) any
type (_, _) moded = Moded_ctx : ('mode, 'a, 'b) t -> ('a, 'b) moded

let variables_vis : type dom modality mode a b mn.
    (mode, a, b) t ->
    (dom, modality, mode) Modality.t ->
    mn variables ->
    (mn, dom Binding.t) CubeOf.t ->
    (mode, (b, (modality, mn) dim_entry) snoc) any =
 fun ctx modality (Variables (m, mn, xs)) vars ->
  let (Plus af) = N.plus (NICubeOf.out N.zero xs) in
  Any_ctx (vis ctx modality m mn xs vars af)

let cube_vis ctx modality x vars =
  let m = CubeOf.dim vars in
  vis ctx modality m (D.plus_zero m) (NICubeOf.singleton (binder_name_of_option x)) vars (Suc Zero)

let vis_fields (Permute { perm; level; ctx }) xs vars fields fplus af =
  let (Plus bf) = N.plus (N.plus_right af) in
  Permute
    {
      perm = N.perm_plus perm af bf;
      level = level + 1;
      ctx = Ordered.vis_fields ctx xs vars fields fplus bf;
    }

let invis ?name (Permute { perm; level; ctx }) modality vars =
  Permute { perm; level = level + 1; ctx = Ordered.invis ?name ctx modality vars }

type (_, _, _, _, _) locked =
  | Locked :
      ('b, 'cod, 'modality, 'dom, 'bm) plus_lock * ('dom, 'a, 'bm) t
      -> ('cod, 'a, 'b, 'modality, 'dom) locked

let lock : type dom modality cod a b.
    (cod, a, b) t -> (dom, modality, cod) Modality.t -> (cod, a, b, modality, dom) locked =
 fun (Permute { perm; level; ctx }) lock ->
  let (Locked (al, ctx)) = Ordered.lock ctx lock in
  Locked (al, Permute { perm; level; ctx })

let lock_to : type dom modality cod a b bm.
    (cod, a, b) t ->
    (dom, modality, cod) Modality.t ->
    (b, cod, modality, dom, bm) plus_lock ->
    (dom, a, bm) t =
 fun (Permute { perm; level; ctx }) lock al ->
  let ctx = Ordered.lock_to ctx lock al in
  Permute { perm; level; ctx }

let raw_length (Permute { perm; ctx; _ }) = N.perm_dom perm (Ordered.raw_length ctx)
let level (Permute { level; _ }) = level
let mode (Permute { ctx; _ }) = Ordered.mode ctx

type (_, _, _) maybe_locked =
  | Maybe_locked :
      ('mode, 'a, 'bm) t
      * ('b, 'mode, 'm, 'mode, 'bm) plus_lock
      * ('mode, 'm, 'mode Modality.id, 'mode) Modalcell.t
      -> ('mode, 'a, 'b) maybe_locked

(* Lock the context, if a degeneracy degenerating some directions is locking. *)
let maybe_lock_dims : type mode a b d.
    (mode, a, b) t -> mode Modalcell.parametric_locker -> d D.t -> (mode, a, b) maybe_locked =
 fun ctx (Modalcell.Locker (locker, counit)) d ->
  if locking_dims d then
    let (Locked (plus_lock, ctx)) = lock ctx locker in
    Maybe_locked (ctx, plus_lock, counit)
  else Maybe_locked (ctx, plus_no_lock (mode ctx), Modalcell.id2 (mode ctx))

let maybe_lock : type mode a b x y.
    (mode, a, b) t -> mode Modalcell.parametric_locker -> (x, y) deg -> (mode, a, b) maybe_locked =
 fun ctx locker fa ->
  let (Wrap d) = degenerated_dims fa in
  maybe_lock_dims ctx locker d

let empty mode = Permute { perm = N.perm_id N.zero; level = 0; ctx = Ordered.empty mode }

let total_locks : type mode a b. (mode, a, b) t -> mode Modality.tgt_wrapped =
 fun (Permute { ctx; _ }) -> Ordered.total_locks ctx

let tctx (Permute { ctx; _ }) = Ordered.checked_length ctx
let apps (Permute { ctx; _ }) = Ordered.apps ctx

(* Lookup is the only place where the permutations are used nontrivially: we apply the permutation to the raw index before looking it up. *)
let lookup (Permute { perm; ctx; _ }) i = Ordered.lookup ctx (N.perm_apply perm (fst i), snd i)
let find_level (Permute { ctx; _ }) x = Ordered.find_level ctx x
let level_has_fields (Permute { ctx; _ }) x = Ordered.level_has_fields ctx x
let name_of_level (Permute { ctx; _ }) x = Ordered.name_of_level ctx x

type 'dmode cube_of_level = 'dmode Ordered.cube_of_level =
  | Cube_of_level : ('n, 'dmode Binding.t) CubeOf.t * ('k, 'n) sface -> 'dmode cube_of_level

let cube_of_level (Permute { ctx; _ }) dmode x = Ordered.cube_of_level ctx dmode x

let replace_bindings (Permute { perm; level; ctx }) dmode tbl =
  Permute { perm; level; ctx = Ordered.replace_bindings ctx dmode tbl }

let env (Permute { ctx; _ }) = Ordered.env ctx

let ext (Permute { perm; level; ctx }) modality xs ty =
  let ctx, _ = Ordered.ext ctx modality xs ty in
  Permute { perm = Insert (perm, Top); level = level + 1; ctx }

let ext_let ?dirt (Permute { perm; level; ctx }) modality xs tm =
  let ctx, _ = Ordered.ext_let ?dirt ctx modality xs tm in
  Permute { perm = Insert (perm, Top); level = level + 1; ctx }

(* Permute the raw indices of a context, before looking them up in it. *)
let permute_raw (Permute { perm; level; ctx }) p = Permute { perm = N.perm_comp p perm; level; ctx }

(* Replace the names of the variables in a context, given in their raw order. *)
let rename (Permute { perm; level; ctx }) xs =
  Permute { perm; level; ctx = Ordered.rename ctx (Bwv.permute xs perm) }

(* Extend a context by an alias: a raw variable whose name refers directly to a given value, without extending the checked context.  Unlike with ext_let, the value is not wrapped as a let-bound variable, since there is no variable for it to be read back as. *)
let ext_alias ?dirt (Permute { perm; level; ctx }) modality x v =
  let b = Binding.make ?dirt None v in
  let ctx =
    Ordered.alias ctx modality D.zero (D.plus_zero D.zero)
      (NICubeOf.singleton (binder_name_of_option x))
      (CubeOf.singleton b) (Suc Zero) in
  Permute { perm = Insert (perm, Top); level; ctx }

(* Extend a context by a let-bound variable whose value failed to typecheck, so that it is bound to a failed value, of a failed type since we don't know its type.  Anything that needs to inspect it then fails silently. *)
let ext_failed_let ctx modality xs =
  let ty = failed_type (Modality.src modality) in
  ext_let ctx modality xs
    { tm = failed (Modality.src modality) (Lazy.from_val ty); ty = Lazy.from_val ty }

(* Remove the last cube entry in a context.  This only works if it is a pure cube variable with no fields and the context has not been permuted after its addition.  We also return the dimension and modality of that entry. *)
type (_, _, _) pop =
  | Pop :
      ('mode, 'a, 'b) t
      * ('a N.suc, 'asuc) Eq.t
      * (('b, ('modality, 'n) dim_entry) snoc, 'bn) Eq.t
      * 'n D.t
      * ('dom, 'modality, 'mode) Modality.t
      -> ('mode, 'asuc, 'bn) pop

let pop : type mode a b. (mode, a, b) t -> ((mode, a, b) pop, string) Result.t =
 fun (Permute { ctx; perm; level }) ->
  match (Ordered.pop ctx, perm) with
  | Some (Pop (ctx, Eq, Eq, n, f)), Insert (perm, Top) ->
      Ok (Pop (Permute { ctx; perm; level }, Eq, Eq, n, f))
  | Some (Pop (ctx, Eq, Eq, n, f)), Id -> Ok (Pop (Permute { ctx; perm = Id; level }, Eq, Eq, n, f))
  | Some (Pop (_, Eq, Eq, _, _)), Insert (_, Pop _) -> Error "nonidentity permutation"
  | None, _ -> Error "empty or locked"

let lam (Permute { ctx; _ }) tm = Ordered.lam ctx tm

let forget_levels (Permute { perm; ctx; level; _ }) forget =
  let ctx = Ordered.forget_levels ctx forget in
  Permute { perm; level; ctx }

(* Augment an ordered context by the identity permutation *)
let of_ordered ?level ctx =
  let level =
    match level with
    | None -> Ordered.length ctx
    | Some level -> level in
  Permute { perm = Id; level; ctx }

(* Peel off enough locks to make up a supplied modality, along with any entries between them. *)
type (_, _, _, _) remove_lock =
  | Remove_lock :
      ('cod, 'a, 'b) t * ('b, 'cod, 'modality, 'mode, 'bc) plus_with_locks
      -> ('cod, 'modality, 'mode, 'bc) remove_lock

let remove_lock : type mode modality cod a bc.
    (mode, a, bc) t -> (mode, modality, cod) Modality.t -> (cod, modality, mode, bc) remove_lock =
 fun (Permute { ctx; level; _ }) modality ->
  let (Remove_lock (ctx, bc)) = Ordered.remove_lock ctx modality in
  (* We save the level of the old, longer, context, so that when new level variables are created in the new shorter context there's no chance they'll conflict with level variables from the old context.  *)
  Remove_lock (of_ordered ~level ctx, bc)

let remove_locks : type cod mode modality a b bc.
    (mode, a, bc) t -> (b, cod, modality, mode, bc) plus_with_locks -> (cod, b) any =
 fun (Permute { ctx; level; _ }) plus ->
  let (Any (ctx, _)) = Ordered.remove_locks ctx plus in
  Any_ctx (of_ordered ~level ctx)

let remove_locks_weakened : type cod mode modality a b bc.
    (mode, a, bc) t -> Code.t -> (b, cod, modality, mode, bc) plus_with_locks -> (cod, a, b) t =
 fun (Permute { ctx; level; perm; _ }) code plus ->
  let ctx = Ordered.remove_locks_weakened ctx code plus in
  Permute { ctx; level; perm }

type (_, _, _, _, _) replaced_locks =
  | Replaced :
      ('mode, 'a, 'bs) t * ('b, 'cod, 'src, 'mode, 'bs) plus_lock
      -> ('mode, 'src, 'cod, 'a, 'b) replaced_locks

let replace_locks : type cod mode tgt src a b bt.
    (mode, a, bt) t ->
    Code.t ->
    (b, cod, tgt, mode, bt) plus_with_locks ->
    (mode, src, cod) Modality.t ->
    (mode, src, cod, a, b) replaced_locks =
 fun (Permute { ctx; level; perm; _ }) code plus_tgt src ->
  let (Replaced (ctx, plus_src)) = Ordered.replace_locks ctx code plus_tgt src in
  Replaced (Permute { ctx; level; perm }, plus_src)
