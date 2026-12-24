open Util
open Dim
open Term
open Origin

(* When "linking" a pre-compiled file with the current run, we need to walk the unmarshaled terms and replace the old autonumbers of files, from when the file was compiled, with the current ones. *)

let rec term : type mode a s. (File.t -> File.t) -> (mode, a, s) term -> (mode, a, s) term =
 fun f tm ->
  match tm with
  | Var i -> Var i
  | Const c -> Const (Constant.remake f c)
  | Meta (m, s) -> Meta (Meta.remake f m, s)
  | Field (e, Modal (modality, al, tm), fld, fldins) ->
      Field (e, Modal (modality, al, term f tm), fld, fldins)
  | UU (mode, n) -> UU (mode, n)
  | Inst (energy, tm, args) ->
      Inst (energy, term f tm, TubeOf.mmap { map = (fun _ [ x ] -> term f x) } [ args ])
  | Pi { x; filter; doms = Modal (modality, al, doms); cods } ->
      Pi
        {
          x;
          filter;
          doms = Modal (modality, al, CubeOf.mmap { map = (fun _ [ x ] -> term f x) } [ doms ]);
          cods = CodCube.mmap { map = (fun _ [ Cod (filt, x) ] -> Cod (filt, term f x)) } [ cods ];
        }
  | App (energy, fn, m, filter, Modal (modality, al, args)) ->
      App
        ( energy,
          term f fn,
          m,
          filter,
          Modal (modality, al, CubeOf.mmap { map = (fun _ [ x ] -> term f x) } [ args ]) )
  | Constr (c, n, args) ->
      Constr
        ( c,
          n,
          List.map
            (fun (Term.Modal (filter, al, arg)) ->
              Modal (filter, al, CubeOf.mmap { map = (fun _ [ x ] -> term f x) } [ arg ]))
            args )
  | Act (e, tm, s, sort) -> Act (e, term f tm, s, sort)
  | Key v -> Key { v with tm = term f v.tm }
  | Let l -> Let { l with tm = term f l.tm; body = term f l.body }
  | Letonly { termctx = tc; env = e; tm = body; ty; abbreviable } ->
      Letonly
        { termctx = termctx f tc; env = env f e; tm = term f body; ty = term f ty; abbreviable }
  | Stuck_meta (v, tm) -> Stuck_meta (Meta.remake f v, term f tm)
  | Lam (x, p, filter, body) -> Lam (x, p, filter, term f body)
  | Struct { eta; dim; fields = flds; energy } ->
      Struct
        {
          eta;
          dim;
          fields =
            Mbwd.map
              (fun (Term.StructfieldAbwd.Entry (fld, x)) ->
                Term.StructfieldAbwd.Entry (fld, structfield f x))
              flds;
          energy;
        }
  | Match { tm; plus_lock; window; dim; motive; branches; display } ->
      Match
        {
          tm = term f tm;
          plus_lock;
          window;
          dim;
          motive =
            (match motive with
            | `Explicit motive -> `Explicit (term f motive)
            | (`Implicit | `Nondep) as motive -> motive);
          branches = Constr.Map.map (branches_of_constr f) branches;
          display = Option.map (fun (tc, ty) -> (termctx f tc, term f ty)) display;
        }
  | Split s ->
      Split
        {
          s with
          tm = term f s.tm;
          boundary = split_boundary f s.boundary;
          body = term f s.body;
          motive = Option.map (term f) s.motive;
        }
  | Realize tm -> Realize (term f tm)
  | Canonical can -> Canonical (canonical f can)
  | Unshift (n, plusmap, tm) -> Unshift (n, plusmap, term f tm)
  | Unact (o, tm) -> Unact (o, term f tm)
  | Shift (n, plusmap, tm) -> Shift (n, plusmap, term f tm)
  | Failed energy -> Failed energy
  | Overflow -> Overflow

and split_boundary : type dom window aw a a2.
    (File.t -> File.t) ->
    (dom, window, aw, a, a2) split_boundary ->
    (dom, window, aw, a, a2) split_boundary =
 fun f -> function
  | No_boundary -> No_boundary
  | Boundary { name; tms } ->
      Boundary { name; tms = CubeOf.mmap { map = (fun _ [ x ] -> Option.map (term f) x) } [ tms ] }

and branches_of_constr : type mode a n.
    (File.t -> File.t) -> (mode, a, n) branches -> (mode, a, n) branches =
 fun f (Branches brs) ->
  Branches
    (BranchPbijmap.mmap
       {
         map =
           (fun _ [ br ] ->
             match br with
             | Branch b -> Branch { b with tm = term f b.tm }
             | Failed_branch -> Failed_branch
             | Unchecked_branch -> Unchecked_branch);
       }
       [ brs ])

and dataconstr : type mode a m.
    (File.t -> File.t) -> (mode, a, m) dataconstr -> (mode, a, m) dataconstr =
 fun f (Dataconstr tys) ->
  Dataconstr
    (ConstrtypePbijmap.mmap
       { map = (fun _ [ Constrtype (raising, ty) ] -> Constrtype (raising, term f ty)) }
       [ tys ])

and recursion : (File.t -> File.t) -> Positivity.recursion -> Positivity.recursion =
 fun _ -> function
  | `Nonrecursive -> `Nonrecursive
  | `Direct -> `Direct
  | `Recursive -> `Recursive
  | `Unknown _ ->
      (* This case can't currently happen: Unknown values are never written to compiled files, as they are only created by holes during interactive mode.  This may change once we have unification variables, which could result in an Unknown being written to a compile file.  In that case, the Unknown data should also store the ref cell of the unifier's value which contains its recursiveness verdict, and so here we can look that up and return it. *)
      Reporter.fatal (Anomaly "Unknown recursion during linking")

and canonical : type mode a. (File.t -> File.t) -> (mode, a) canonical -> (mode, a) canonical =
 fun f can ->
  match can with
  | Data { indices; evaldim; constrs; recursive; hints; tyfam } ->
      Data
        {
          indices;
          evaldim;
          constrs = Abwd.map (dataconstr f) constrs;
          recursive = recursion f recursive;
          hints;
          tyfam = term f tyfam;
        }
  | Codata { eta; opacity; hints; evaldim; dim; plusdim; fields; fibrancy; is_glue } ->
      let fibrancy =
        match fibrancy with
        | None -> None
        | Some fib ->
            let structfields flds =
              Mbwd.map
                (fun (StructfieldAbwd.Entry (fld, x)) ->
                  StructfieldAbwd.Entry (fld, structfield f x))
                flds in
            Some
              {
                fib with
                ty = term f fib.ty;
                trr = structfields fib.trr;
                trl = structfields fib.trl;
                liftr = structfields fib.liftr;
                liftl = structfields fib.liftl;
              } in
      Codata
        {
          eta;
          opacity;
          hints;
          evaldim;
          dim;
          plusdim;
          fields =
            Mbwd.map
              (fun (CodatafieldAbwd.Entry (fld, x)) -> CodatafieldAbwd.Entry (fld, codatafield f x))
              fields;
          fibrancy;
          is_glue;
        }

and structfield : type mode n a s i et.
    (File.t -> File.t) ->
    (i, mode * (n * a * s * et)) Term.Structfield.t ->
    (i, mode * (n * a * s * et)) Term.Structfield.t =
 fun f fld ->
  match fld with
  | Lower (adj, plus_lock, tm, lbl) -> Lower (adj, plus_lock, term f tm, lbl)
  | Higher (adj, plus_lock, m) ->
      Higher
        ( adj,
          plus_lock,
          PlusPbijmap.mmap
            {
              map =
                (fun _ [ x ] ->
                  match x with
                  | Some (PlusFam (rb, x)) -> Some (PlusFam (rb, term f x))
                  | None -> None);
            }
            [ m ] )
  | LazyHigher _ -> Reporter.fatal (Anomaly "lazy higher field can't be linked")

and codatafield : type mode a m n i et.
    (File.t -> File.t) ->
    (i, mode * a * m * n * et) Codatafield.t ->
    (i, mode * a * m * n * et) Codatafield.t =
 fun f (Codatafield (x, adj, plus_lock, fld)) ->
  Codatafield
    ( x,
      adj,
      plus_lock,
      match fld with
      | Lower ty -> Lower (term f ty)
      | Higher (tc, tys) ->
          Higher
            ( termctx f tc,
              FieldtypePbijmap.mmap
                { map = (fun _ [ Fieldtype (rb, ty) ] -> FieldtypeFam.Fieldtype (rb, term f ty)) }
                [ tys ] ) )

and env : type mode a n b. (File.t -> File.t) -> (mode, a, n, b) env -> (mode, a, n, b) env =
 fun f e ->
  match e with
  | Emp (mode, n) -> Emp (mode, n)
  | Ext ({ env = e; values = Modal (modality, al, xs); _ } as ext) ->
      Ext
        {
          ext with
          env = env f e;
          values = Modal (modality, al, CubeOf.mmap { map = (fun _ [ x ] -> term f x) } [ xs ]);
        }
  | Lock k -> Lock { k with env = env f k.env }
  | Prekey k -> Prekey { k with env = env f k.env }

and entry : type dom modality mode bb bm f mn b.
    (File.t -> File.t) ->
    (dom, modality, mode, f, mn, b, bb, bm) entry ->
    (dom, modality, mode, f, mn, b, bb, bm) entry =
 fun f e ->
  let bindings =
    CubeOf.mmap
      {
        map =
          (fun _ [ (b : (dom, bm) binding) ] : (dom, bm) binding ->
            match b with
            | Known { ty; tm } -> Known { ty = term f ty; tm = Option.map (term f) tm }
            | Missing e -> Missing e);
      }
      [ e.bindings ] in
  { e with bindings }

and termctx_ordered : type mode a b.
    (File.t -> File.t) -> (mode, a, b) ordered_termctx -> (mode, a, b) ordered_termctx =
 fun f ctx ->
  match ctx with
  | Emp mode -> Emp mode
  | Ext (ctx, e, ax) -> Ext (termctx_ordered f ctx, entry f e, ax)
  | Lock (ctx, lock) -> Lock (termctx_ordered f ctx, lock)
  | Weaken (ctx, code) -> Weaken (termctx_ordered f ctx, code)

and termctx : type mode a b. (File.t -> File.t) -> (mode, a, b) termctx -> (mode, a, b) termctx =
 fun f (Permute (p, ctx)) -> Permute (p, termctx_ordered f ctx)

let metadef : type mode x y z.
    (File.t -> File.t) -> (mode, x, y, z) Metadef.t -> (mode, x, y, z) Metadef.t =
 fun f data ->
  let termctx = termctx f data.termctx in
  let ty = term f data.ty in
  let tm =
    match data.tm with
    | `Defined tm -> `Defined (term f tm)
    | x -> x in
  let recursion = recursion f data.recursion in
  let owner = Option.map (Constant.remake f) data.owner in
  { data with tm; termctx; ty; recursion; owner }
