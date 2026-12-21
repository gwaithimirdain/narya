open Bwd
open Util
open Dim
open Modal
open Core
open Tctx
open Origin
open Value
open Variables
open Reporter

(* Here we bootstrap the HOTT fibrancy data using definitions that are parsed and checked.  The Narya code for this is stored in the following three source files, dropped here with ppx_blob, with markers that are filled by the parts for the added directions of parametricity of the type theory (see Template). *)

(* The type theory in which to bootstrap a given one.  The bootstrap refers to the added directions only by their letters, and to the modes and modalities of the mode theory only by their default names, so we discard their renamings, which could otherwise clash with the names that the bootstrap defines.  We also discard the overrides of the transparencies of modalities, which are keyed by their names and don't affect the bootstrap (and are applied when it is loaded anyway). *)
let bootstrap_options (options : Options.t) : Options.t =
  {
    options with
    directions = List.map (fun (d : Options.direction) -> { d with names = [] }) options.directions;
    modes = [];
    modalities = [];
    modalcells = [];
    transparencies = [];
  }

(* The modes of the installed mode theory, by name, each with whether it is discrete (for the directions of parametricity that the mode theory's discrete modes are discrete for). *)
let modes () =
  List.map
    (fun (name, Modal.Mode.Wrap m) ->
      let (Wrap np) = Modal.Mode.nonparametric m in
      ( name,
        match D.compare_zero np with
        | Zero -> false
        | Pos _ -> true ))
    (Modal.Mode.all ())

(* In a mode theory with several modes, the constants of the bootstrap at each mode are prefixed by its name (see Template.at_mode).  In one with a single mode, which is Type, they are not. *)
let prefixed () = List.length (Modal.Mode.all ()) > 1

(* The name of a constant of the bootstrap at a mode. *)
let at_mode mode name = if prefixed () then mode :: name else name

(* The bootstrap files for a type theory with the given modes: a copy of each for each mode, with the parts for the directions of parametricity that it isn't discrete for. *)
let sources (modes : (string * bool) list) (options : Options.t) =
  let blobs = [ [%blob "visible.ny"]; [%blob "isfibrant.ny"]; [%blob "fibrancy.ny"] ] in
  let fill discrete =
    Template.fill
      (List.filter_map
         (fun (d : Options.direction) ->
           if discrete && List.mem d.letter options.discrete then None else Some (d.letter, d.arity))
         options.directions) in
  (* The constants defined at any mode, which are those of a nondiscrete one. *)
  let defined = List.concat_map (fun blob -> Template.defined (fill false blob)) blobs in
  match
    List.map
      (fun blob ->
        if prefixed () then
          String.concat "\n\n"
            (List.map
               (fun (mode, discrete) -> Template.at_mode defined mode (fill discrete blob))
               modes)
        else fill false blob)
      blobs
  with
  | [ visible; isfibrant; fibrancy ] -> (visible, isfibrant, fibrancy)
  | _ -> fatal (Anomaly "wrong number of bootstrap files")

(* First we define some stripped-down versions of the batch file loading functions. *)

let rec batch p src =
  match Parser.Command.Parse.final p with
  | Eof -> ()
  | Bof _ ->
      let p, src = Parser.Command.Parse.restart_parse p src in
      batch p src
  | cmd ->
      let _ =
        Parser.Command.execute
          ~action_taken:(fun _ -> ())
          ~get_file:(fun _ -> fatal (Anomaly "can't load files during bootstrapping"))
          ~declare_option:(fun _ -> fatal (Anomaly "can't set options during bootstrapping"))
          cmd in
      let p, src = Parser.Command.Parse.restart_parse p src in
      batch p src

let bootstrap title content =
  let title = Some title in
  let p, src = Parser.Command.Parse.start_parse (`String { title; content } : Asai.Range.source) in
  batch p src

(* For frobnicating things, we need to look up the defined terms that result from the bootstrapping. *)
let get name =
  match Parser.Scope.lookup name with
  | Some const -> const
  | None -> fatal (Anomaly (String.concat "." name ^ " not in scope"))

(* Modify the body of a case tree under all its lambda abstractions. *)
type ('mode, 's) under_lams = { under : 'a. ('mode, 'a, 's) Term.term -> ('mode, 'a, 's) Term.term }

let rec under_lams : type mode a s.
    (mode, a, s) Term.term -> (mode, s) under_lams -> (mode, a, s) Term.term =
 fun tm f ->
  match tm with
  | Lam (x, d, m, body) -> Lam (x, d, m, under_lams body f)
  | _ -> f.under tm

(* Move the boundary of a case tree consisting of lambda abstractions ending in a leaf up to the start, making it a kinetic abstraction. *)
let rec unrealize : type mode a.
    (mode, a, potential) Term.term -> (mode, a, kinetic) Term.term option =
 fun tm ->
  match tm with
  | Realize tm -> Some tm
  | Lam (x, d, m, body) -> Option.map (fun body -> Term.Lam (x, d, m, body)) (unrealize body)
  | _ -> None

(* glue, and the bootstrapped constants about it, abstract over zero-dimensional unmodal parameters (see Term.glue_scope).  We walk through such abstractions, recording their scope in a witness, to modify or extract the term inside them. *)
type ('mode, 's) under_zero = {
  under : 'a. ('mode, 'a) Term.zero_params -> ('mode, 'a, 's) Term.term -> ('mode, 'a, 's) Term.term;
}

let rec under_zero_params : type mode a s.
    string ->
    int ->
    (mode, a) Term.zero_params ->
    (mode, a, s) Term.term ->
    (mode, s) under_zero ->
    (mode, a, s) Term.term =
 fun name n params tm f ->
  if n = 0 then f.under params tm
  else
    match tm with
    | Lam (x, d, m, body) -> (
        match
          (D.compare_zero (dim_variables x), Modality.compare_id (Modality.filter_modality m))
        with
        | Zero, Eq -> Lam (x, d, m, under_zero_params name (n - 1) (Zero_param params) body f)
        | _ -> fatal (Anomaly (name ^ " has a parameter of wrong dimension or modality")))
    | _ -> fatal (Anomaly (name ^ " has too few parameters"))

type (_, _) zero_body =
  | Zero_body : ('mode, 'a) Term.zero_params * ('mode, 'a, 's) Term.term -> ('mode, 's) zero_body

let rec zero_params_body : type mode a s.
    string -> int -> (mode, a) Term.zero_params -> (mode, a, s) Term.term -> (mode, s) zero_body =
 fun name n params tm ->
  if n = 0 then Zero_body (params, tm)
  else
    match tm with
    | Lam (x, _, m, body) -> (
        match
          (D.compare_zero (dim_variables x), Modality.compare_id (Modality.filter_modality m))
        with
        | Zero, Eq -> zero_params_body name (n - 1) (Zero_param params) body
        | _ -> fatal (Anomaly (name ^ " has a parameter of wrong dimension or modality")))
    | _ -> fatal (Anomaly (name ^ " has too few parameters"))

(* The number of parameters of glue (see Term.glue_scope). *)
let glue_arity = 11

(* We do all of this separately for each mode.  MODALTODO: In the case of pi-types we should do it separately for each modality.  At present, we only bootstrap the fibrancy of non-modal pi-types. *)

(* Print the source of the bootstrap of a type theory. *)
let print (options : Options.t) : unit =
  Dim.Dir.bootstrapping := true;
  Top.cmdline_options := Some (bootstrap_options options);
  Top.run_top ~interactive:false @@ fun () ->
  let visible, isfibrant, fibrancy = sources (modes ()) options in
  print_string visible;
  print_string isfibrant;
  print_string fibrancy

(* Bootstrap a type theory, writing the result to a file. *)
let run (options : Options.t) (ofile : string) : unit =
  (* Wrap everything in the standard effect handlers.  The type theory is installed by run_top itself, from these options recorded as those of the command line. *)
  (* We check the bootstrap files in the static direction of higher observational type theory, but without its fibrancy, which is what they define (see Dim.Dir.bootstrapping). *)
  Dim.Dir.bootstrapping := true;
  Top.cmdline_options := Some (bootstrap_options options);
  Top.run_top ~interactive:false @@ fun () ->
  let modes = modes () in
  let visible, isfibrant, fibrancy = sources modes options in

  (* Load the visible bootstrap file, which defines glue. *)
  Check.gel_ok := true;
  bootstrap "visible bootstrap" visible;
  Check.gel_ok := false;
  List.iter
    (fun (mode, _) ->
      let get name = get (at_mode mode name) in
      let glue = get [ "glue" ] in

      (* Mark glue as being glue. *)
      match Global.find_const glue with
      | Definition (type mode) ({ tm = `Defined tm; mode; _ } : mode Global.definition_args) ->
          let mark : type a.
              (mode, a) Term.zero_params ->
              (mode, a, potential) Term.term ->
              (mode, a, potential) Term.term =
           fun params body ->
            match (Term.compare_zero_params params Term.glue_params, body) with
            | Eq, Canonical (Codata c) -> (
                match (D.compare c.dim Hott.dim, c.eta) with
                | Eq, Eta -> Canonical (Codata { c with is_glue = Some Glue })
                | _ -> fatal (Anomaly "glue has wrong dimension"))
            | _ -> fatal (Anomaly "glue has wrong shape") in
          Global.set glue mode (under_zero_params "glue" glue_arity Zero_params tm { under = mark })
      | _ -> fatal (Anomaly "glue undefined"))
    modes;

  (* Load the hidden isfibrant bootstrap file *)
  let isfibrant_file = File.isfibrant_bootstrap in
  let isfibrant_export =
    Origin.with_file ~holes_allowed:false isfibrant_file @@ fun () ->
    bootstrap "isfibrant bootstrap" isfibrant;
    List.iter
      (fun (mode, _) ->
        let get name = get (at_mode mode name) in
        (* Use this to compute the types of fibrancy fields. *)
        let isfibrant = get [ "isFibrant" ] in
        match Global.find_const isfibrant with
        | Definition
            {
              tm =
                `Defined
                  (Lam
                     ( x,
                       _,
                       modality,
                       Canonical (Codata { eta = Noeta; evaldim; dim; plusdim; fields; _ }) ));
              mode;
              _;
            } -> (
            match
              ( D.compare_zero (dim_variables x),
                D.compare_zero evaldim,
                D.compare_zero dim,
                Modality.compare_id (Modality.filter_modality modality) )
            with
            | Zero, Zero, Zero, Eq ->
                let Eq = D.plus_uniq plusdim (D.zero_plus dim) in
                (* The higher fields other than transport and lifting are the corecursive 'id' fields, one for each direction that has fibrancy.  A mode that is discrete for a direction has none for it, so we collect them from all the modes. *)
                let transport = [ "trr"; "liftr"; "trl"; "liftl" ] in
                Fibrancy.id_fields :=
                  !Fibrancy.id_fields
                  @ Bwd.fold_right
                      (fun (Term.CodatafieldAbwd.Entry (f, _)) acc ->
                        if List.mem (Field.to_string f) transport || Fibrancy.is_id_field f then acc
                        else
                          match Fibrancy.singleton_of_dim (Field.dim f) with
                          | Some one -> Fibrancy.Id_field (one, f) :: acc
                          | None -> acc)
                      fields [];
                Fibrancy.fields :=
                  Fibrancy.FieldsMap.add mode
                    (* The recursive "id" field is not exposed to the user; they access it simply by instantiating higher-dimensional types. *)
                    (Bwd.filter
                       (fun (Term.CodatafieldAbwd.Entry (f, _)) -> not (Fibrancy.is_id_field f))
                       fields)
                    !Fibrancy.fields
            | _ -> fatal (Anomaly "isFibrant has wrong dimension or modality"))
        | _ -> fatal (Anomaly "isFibrant has wrong shape"))
      modes;
    (* The fibrancy bootstrap file uses this isFibrant. *)
    Parser.Scope.get_export () in

  (* Load the hidden bootstrap file.  This requires that types already *have* fibrancy fields, so it has to be a separate file from hott-isfibrant. *)
  Dim.Dir.end_bootstrap ();
  let fibrancy_file = File.fibrancy_bootstrap in
  ( Origin.with_file ~holes_allowed:false fibrancy_file @@ fun () ->
    Parser.Scope.import_subtree ([], isfibrant_export);
    bootstrap "fibrancy bootstrap" fibrancy;
    List.iter
      (fun (mode, _) ->
        let get name = get (at_mode mode name) in
        let eq_trr = get [ "eq"; "trr" ] in
        let eq_trr2 = get [ "eq"; "trr2" ] in
        let id_rtr = get [ "Id_rtr" ] in
        let fib_rtr = get [ "fib_rtr" ] in
        let glue_rtr = get [ "glue_rtr" ] in
        let fib_pi = get [ "fib_pi" ] in
        let fib_glue = get [ "fib_glue" ] in

        (* We remove the eq.trr's from the definition of fib_rtr, and the eq.trr2's from id_rtr, since they are always unnecessary computationally.  This doesn't seem to materially affect performance, but it's cleaner. *)
        (match Global.find_const fib_rtr with
        | Definition
            (type mode)
            ({
               tm =
                 `Defined
                   (Lam
                      ( aa,
                        aad,
                        aam,
                        Lam (bb, bbd, bbm, Lam (e, ed, em, Struct ({ fields; eta = Noeta; _ } as s)))
                      ));
               mode;
               _;
             } :
              mode Global.definition_args) ->
            let fields =
              Bwd.map
                (function
                  | Term.StructfieldAbwd.Entry
                      ( f,
                        Higher
                          (type f g gmode ag)
                          ((adj, plus_lock, tms) :
                            (_, f, g, gmode) Modalcell.adjunction
                            * (_, _, g, gmode, ag) plus_lock
                            * (_, _, gmode * ag) Term.PlusPbijmap.t) ) ->
                      let tms =
                        Term.PlusPbijmap.mmap
                          {
                            map =
                              (fun _ [ x ] ->
                                Option.map
                                  (function
                                    | Term.PlusFam.PlusFam
                                        (type a)
                                        (( p,
                                           Lam
                                             (type k kn modality dom)
                                             (( b,
                                                bd,
                                                bm,
                                                Realize
                                                  (App
                                                     ( Kinetic,
                                                       App
                                                         ( Kinetic,
                                                           App
                                                             ( Kinetic,
                                                               App
                                                                 ( Kinetic,
                                                                   App
                                                                     ( Kinetic,
                                                                       App
                                                                         (Kinetic, Const c, _, _, _),
                                                                       _,
                                                                       _,
                                                                       _ ),
                                                                   _,
                                                                   _,
                                                                   _ ),
                                                               _,
                                                               _,
                                                               _ ),
                                                           _,
                                                           _,
                                                           _ ),
                                                       _,
                                                       _,
                                                       Modal (modality, plus, tm) )) ) :
                                               k variables
                                               * kn D.t
                                               * (dom, modality, gmode, k, kn) Modality.filter_dim
                                               * _) ) :
                                          _ * (gmode, a, potential) Term.term)
                                      when c = eq_trr -> (
                                        match (Modality.compare_id modality, plus) with
                                        | Eq, Plus_lock (Zero _, Zero) ->
                                            Term.PlusFam.PlusFam
                                              ( p,
                                                Lam
                                                  ( b,
                                                    bd,
                                                    bm,
                                                    Realize
                                                      (CubeOf.find_top tm
                                                        : ( gmode,
                                                            (a, (modality, k) dim_entry) Tbwd.snoc,
                                                            kinetic )
                                                          Term.term) ) )
                                        | _ -> fatal (Anomaly "wrong modality in fib_rtr"))
                                    | y -> y)
                                  x);
                          }
                          [ tms ] in
                      Term.StructfieldAbwd.Entry (f, Higher (adj, plus_lock, tms))
                  | s -> s)
                fields in
            Global.set fib_rtr mode
              (Lam (aa, aad, aam, Lam (bb, bbd, bbm, Lam (e, ed, em, Struct { s with fields }))))
        | _ -> ());
        (match Global.find_const id_rtr with
        | Definition
            (type mode)
            ({
               tm =
                 `Defined
                   (Lam
                      ( a0,
                        a0d,
                        a0m,
                        Lam
                          ( a1,
                            a1d,
                            a1m,
                            Lam
                              ( a2,
                                a2d,
                                a2m,
                                Lam
                                  ( b0,
                                    b0d,
                                    b0m,
                                    Lam
                                      ( b1,
                                        b1d,
                                        b1m,
                                        Lam
                                          ( b2,
                                            b2d,
                                            b2m,
                                            Lam
                                              ( e0,
                                                e0d,
                                                e0m,
                                                Lam
                                                  ( e1,
                                                    e1d,
                                                    e1m,
                                                    Lam
                                                      ( e2,
                                                        e2d,
                                                        e2m,
                                                        Lam
                                                          ( x0,
                                                            x0d,
                                                            x0m,
                                                            Lam (x1, x1d, x1m, Struct s) ) ) ) ) )
                                      ) ) ) ) ));
               mode;
               _;
             } :
              mode Global.definition_args) ->
            let field_mapper : type mode n a s et.
                (mode * (n * a * s * et)) Term.StructfieldAbwd.entry ->
                (mode * (n * a * s * et)) Term.StructfieldAbwd.entry = function
              | Term.StructfieldAbwd.Entry (fld, Lower (fld_adj, fld_plus_lock, body, l)) as entry
                -> (
                  (* The HOTT fibrancy fields are always non-modal, so the adjunction is the identity; we establish that here so the field's term lives at the ambient mode. *)
                  match Modalcell.compare_adjunction_id fld_adj with
                  | Neq -> entry
                  | Eq -> (
                      let Eq = plus_lock_id fld_plus_lock in
                      match body with
                      | Lam
                          (type k kn dom' modality')
                          (( b,
                             bd,
                             bm,
                             Realize
                               (App
                                  (type dom modality n m)
                                  (( Kinetic,
                                     App
                                       ( Kinetic,
                                         App
                                           ( Kinetic,
                                             App
                                               ( Kinetic,
                                                 App
                                                   ( Kinetic,
                                                     App
                                                       ( Kinetic,
                                                         App
                                                           ( Kinetic,
                                                             App
                                                               ( Kinetic,
                                                                 App
                                                                   ( Kinetic,
                                                                     App (Kinetic, Const c, _, _, _),
                                                                     _,
                                                                     _,
                                                                     _ ),
                                                                 _,
                                                                 _,
                                                                 _ ),
                                                             _,
                                                             _,
                                                             _ ),
                                                         _,
                                                         _,
                                                         _ ),
                                                     _,
                                                     _,
                                                     _ ),
                                                 _,
                                                 _,
                                                 _ ),
                                             _,
                                             _,
                                             _ ),
                                         _,
                                         _,
                                         _ ),
                                     _,
                                     _,
                                     Modal (modality, plus, tm) ) :
                                    _
                                    * _
                                    * m D.t
                                    * _
                                    * ( n,
                                        dom,
                                        modality,
                                        mode,
                                        (a, (modality', k) dim_entry) Tbwd.snoc,
                                        kinetic )
                                      Term.modal_term_cube)) ) :
                            k variables
                            * kn D.t
                            * (dom', modality', mode, k, kn) Modality.filter_dim
                            * _)
                        when c = eq_trr2 -> (
                          match (Modality.compare_id modality, plus) with
                          | Eq, Plus_lock (Zero _, Zero) ->
                              Term.StructfieldAbwd.Entry
                                ( fld,
                                  Lower
                                    ( fld_adj,
                                      fld_plus_lock,
                                      Lam
                                        ( b,
                                          bd,
                                          bm,
                                          Realize
                                            (CubeOf.find_top tm
                                              : ( mode,
                                                  (a, (modality', k) dim_entry) Tbwd.snoc,
                                                  kinetic )
                                                Term.term) ),
                                      l ) )
                          | _ -> fatal (Anomaly "wrong modality in rtr"))
                      | _ -> entry))
              | y -> y in
            let fields = Bwd.map field_mapper s.fields in
            Global.set id_rtr mode
              (Lam
                 ( a0,
                   a0d,
                   a0m,
                   Lam
                     ( a1,
                       a1d,
                       a1m,
                       Lam
                         ( a2,
                           a2d,
                           a2m,
                           Lam
                             ( b0,
                               b0d,
                               b0m,
                               Lam
                                 ( b1,
                                   b1d,
                                   b1m,
                                   Lam
                                     ( b2,
                                       b2d,
                                       b2m,
                                       Lam
                                         ( e0,
                                           e0d,
                                           e0m,
                                           Lam
                                             ( e1,
                                               e1d,
                                               e1m,
                                               Lam
                                                 ( e2,
                                                   e2d,
                                                   e2m,
                                                   Lam
                                                     ( x0,
                                                       x0d,
                                                       x0m,
                                                       Lam (x1, x1d, x1m, Struct { s with fields })
                                                     ) ) ) ) ) ) ) ) ) ))
        | _ -> ());

        (* We adjust the case tree boundary for id_pi_rtr, and for the br_pi_rtr of a template, to avoid exposing that constant to the user when a higher fibrancy field is applied only to a function but not a further argument. *)
        List.iter
          (fun name ->
            match Parser.Scope.lookup (at_mode mode name) with
            | None -> ()
            | Some pi_rtr -> (
                match Global.find_const pi_rtr with
                | Definition
                    (type mode)
                    ({ tm = `Defined tm; mode; _ } : mode Global.definition_args) ->
                    Global.set pi_rtr mode
                      (under_lams tm
                         {
                           under =
                             (function
                             | Struct s ->
                                 let fields =
                                   Bwd.map
                                     Term.StructfieldAbwd.(
                                       function
                                       | Entry (fld, Lower (adj, plst, Lam (f, fd, fm, body), l))
                                         -> (
                                           match unrealize body with
                                           | Some tm ->
                                               Entry
                                                 ( fld,
                                                   Lower (adj, plst, Lam (f, fd, fm, Realize tm), l)
                                                 )
                                           | None ->
                                               Entry
                                                 (fld, Lower (adj, plst, Lam (f, fd, fm, body), l)))
                                       | s -> s)
                                     s.fields in
                                 Struct { s with fields }
                             | _ -> fatal (Anomaly (String.concat "." name ^ " has wrong shape")));
                         })
                | _ -> fatal (Anomaly (String.concat "." name ^ " undefined"))))
          ([ "id_pi_rtr" ]
          :: List.map
               (fun (d : Options.direction) -> [ "dir" ^ String.make 1 d.letter ^ "_pi_rtr" ])
               options.directions);

        (* As with id_pi_rtr, so with glue_rtr, whose parameters are those of glue and then a and b. *)
        (match Global.find_const glue_rtr with
        | Definition (type mode) ({ tm = `Defined tm; mode; _ } : mode Global.definition_args) ->
            let realize : type a.
                (mode, a) Term.zero_params ->
                (mode, a, potential) Term.term ->
                (mode, a, potential) Term.term =
             fun _ body ->
              match body with
              | Struct s ->
                  let fields =
                    Bwd.map
                      Term.StructfieldAbwd.(
                        function
                        | Entry
                            ( fld,
                              Lower
                                ( adj,
                                  plst,
                                  Lam
                                    ( r,
                                      rd,
                                      rm,
                                      Struct { dim; fields; eta = Eta; energy = Potential } ),
                                  l ) ) ->
                            let fields =
                              Bwd.map
                                Term.StructfieldAbwd.(
                                  function
                                  | Entry (stfld, Lower (stadj, stplst, Realize y, stl)) ->
                                      Entry (stfld, Lower (stadj, stplst, y, stl))
                                  | _ -> fatal (Anomaly "glue_rtr has wrong shape"))
                                fields in
                            Entry
                              ( fld,
                                Lower
                                  ( adj,
                                    plst,
                                    Lam
                                      ( r,
                                        rd,
                                        rm,
                                        Realize
                                          (Struct { dim; fields; eta = Eta; energy = Kinetic }) ),
                                    l ) )
                        | x -> x)
                      s.fields in
                  Struct { s with fields }
              | _ -> fatal (Anomaly "glue_rtr has wrong shape") in
            Global.set glue_rtr mode
              (under_zero_params "glue_rtr" (glue_arity + 2) Zero_params tm { under = realize })
        | _ -> fatal (Anomaly "glue_rtr undefined"));

        (* Now we pull out the fields from the definition of fib_pi to insert them in Fibrancy.pi. *)
        (match Global.find_const fib_pi with
        | Definition
            {
              tm =
                `Defined
                  (Lam
                     ( a,
                       ad,
                       am,
                       Lam (b, bd, bm, Struct { dim; fields; eta = Noeta; energy = Potential }) ));
              _;
            } -> (
            let _ = (ad, bd) in
            match
              ( D.compare_zero (dim_variables a),
                D.compare_zero (dim_variables b),
                D.compare_zero dim,
                (* The type of fib_pi is "(A : Type) (B : A → Type) → isFibrant ((x : A) → B x)", which in the modal case becomes "(A :: Type) (B : (x :: A) → Type) → isFibrant ((x :: A) → B x)".  So the modality of A can be nontrivial, but that of B should be trivial. *)
                Modality.compare_id (Modality.filter_modality bm) )
            with
            | Zero, Zero, Zero, Eq ->
                (* We rearrange the end of the case trees for tr and lift so that after applying to a single function argument they compute to an abstraction.  This is actually not what we'd want in principle, but we do it for consistency with the higher-dimensional case where we don't seem to have another option. *)
                let fields =
                  Bwd.map
                    (function
                      | Term.StructfieldAbwd.Entry (f, Higher (adj, plus_lock, tms)) ->
                          let tms =
                            Term.PlusPbijmap.mmap
                              {
                                map =
                                  (fun _ [ x ] ->
                                    Option.map
                                      (function
                                        | Term.PlusFam.PlusFam
                                            (p, Lam (f, fd, fm, Lam (a, ad, am, Realize tm))) ->
                                            Term.PlusFam.PlusFam
                                              (p, Lam (f, fd, fm, Realize (Lam (a, ad, am, tm))))
                                        | y -> y)
                                      x);
                              }
                              [ tms ] in
                          Term.StructfieldAbwd.Entry (f, Higher (adj, plus_lock, tms))
                      | s -> s)
                    fields in
                Fibrancy.pi :=
                  Fibrancy.PiValuesMap.add (Modality.filter_modality am) fields !Fibrancy.pi
            | _ -> fatal (Anomaly "fib_pi has wrong dimension or mode"))
        | _ -> fatal (Anomaly "fib_pi has wrong shape"));

        (* And similarly for Fibrancy.glue. *)
        match Global.find_const fib_glue with
        | Definition { tm = `Defined tm; mode; _ } -> (
            let (Zero_body (params, body)) = zero_params_body "fib_glue" glue_arity Zero_params tm in
            match (Term.compare_zero_params params Term.glue_params, body) with
            | Eq, Struct { dim; fields; eta = Noeta; energy = Potential } -> (
                match D.compare dim Hott.dim with
                | Eq -> Fibrancy.glue := Fibrancy.GlueValuesMap.add mode fields !Fibrancy.glue
                | Neq -> fatal (Anomaly "fib_glue has wrong dimension"))
            | _ -> fatal (Anomaly "fib_glue has wrong shape"))
        | _ -> fatal (Anomaly "fib_glue undefined"))
      modes );

  Out_channel.with_open_bin ofile @@ fun chan -> Io.marshal chan isfibrant_file fibrancy_file
