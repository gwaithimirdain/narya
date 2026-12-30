(* A declarative registry of all the mode theories that can be selected by the user.  The name of a mode theory is a list of words, e.g. ["discrete"; "tconn"], so that it can be written in a source file as a sequence of identifier tokens. *)
type name = string list

(* Whether, and with what arity, a theory permits external parametricity.  [`None] means it doesn't; [`One] means it does but only at arity 1; [`Any] means it does at any arity. *)
type extern = [ `None | `One | `Any ]

(* Whether a theory restricts the arity of parametricity. *)
type arity_restriction = [ `One | `Any ]

type entry = {
  (* The canonical name.  The ordinary theories are written this way in an "option modal" command; the discrete variants are not, being selected by a "discrete" clause instead, but they still need a name to be identified by in error messages and in compiled files. *)
  name : name;
  (* Alternate names accepted for the same theory. *)
  aliases : name list;
  (* The corresponding command-line flag, without its leading dash.  Used in error messages, and to build the command-line flag list. *)
  flag : string;
  (* Install this theory's modes, modalities, and cells, with their default names, and record which of them the user can rename (see Gennames.slots).  The transparencies of its modalities are those it gives them by default; the user's overrides of these are applied afterwards, by [Modality.override_transparencies]. *)
  install : unit -> unit;
  (* If this theory is the discrete variant of another one, the name of that other one.  A discrete variant is not selected by name, but by a "discrete" clause on its base theory, as in "option modal ≔ tconn (discrete ≔ p)". *)
  discrete_of : name option;
  (* Whether this theory requires parametricity, i.e. forbids higher observational type theory. *)
  requires_parametric : bool;
  (* Whether this theory permits external parametricity. *)
  external_ok : extern;
  (* Whether this theory restricts the arity of parametricity. *)
  arity_ok : arity_restriction;
  (* A short description, for the command-line usage message. *)
  doc : string;
}

(* The default entry, which the individual theories below override. *)
let default =
  {
    name = [ "trivial" ];
    aliases = [];
    flag = "trivial";
    install = Trivial.install;
    discrete_of = None;
    requires_parametric = false;
    (* External parametricity requires a mode theory that explicitly permits it. *)
    external_ok = `None;
    arity_ok = `Any;
    doc = "The trivial mode theory (a single mode with no nontrivial modalities)";
  }

(* The discrete variants are generative functors, applied only when the theory is installed, because they read the directions that the theory is discrete in (Dim.discrete_dims), which are not known until the options have been processed. *)
let all : entry list =
  [
    default;
    {
      default with
      name = [ "coreflector" ];
      aliases = [ [ "crisp" ] ];
      flag = "coreflector";
      install = Coreflector.install (module Coreflector.Ordinary : Coreflector.Variant);
      doc = "The coreflector mode theory";
    };
    {
      default with
      name = [ "discrete"; "coreflector" ];
      flag = "discrete-coreflector";
      install =
        (fun () -> Coreflector.install (module Coreflector.Discrete () : Coreflector.Variant) ());
      discrete_of = Some [ "coreflector" ];
      requires_parametric = true;
      external_ok = `One;
      doc = "The discrete coreflector mode theory";
    };
    {
      default with
      name = [ "comonad" ];
      flag = "comonad";
      install = Comonad.install (module Comonad.Ordinary : Comonad.Variant);
      doc = "The comonad mode theory (a non-idempotent comonad ♭, not locally posetal)";
    };
    {
      default with
      name = [ "discrete"; "comonad" ];
      flag = "discrete-comonad";
      install = (fun () -> Comonad.install (module Comonad.Discrete () : Comonad.Variant) ());
      discrete_of = Some [ "comonad" ];
      requires_parametric = true;
      external_ok = `Any;
      doc = "The discrete comonad mode theory";
    };
    {
      default with
      name = [ "comonad"; "with"; "coreflector" ];
      flag = "comonad-with-coreflector";
      install = Comonad_coreflector.install;
      doc =
        "The comonad with coreflector mode theory (a coreflector ♭ and a non-idempotent comonad □, unrelated; not locally posetal)";
    };
    {
      default with
      name = [ "monad" ];
      flag = "monad";
      install = Monad_theory.install;
      doc = "The monad mode theory (a non-idempotent monad ♯, not locally posetal)";
    };
    {
      default with
      name = [ "reflector" ];
      flag = "reflector";
      install = Reflector.install;
      doc = "The reflector mode theory";
    };
    {
      default with
      name = [ "spatial" ];
      flag = "spatial";
      install = Spatial.install (module Spatial.Ordinary : Spatial.Variant);
      doc = "The spatial mode theory (coreflector ♭ left adjoint to reflector ♯)";
    };
    {
      default with
      name = [ "discrete"; "spatial" ];
      flag = "discrete-spatial";
      install = (fun () -> Spatial.install (module Spatial.Discrete () : Spatial.Variant) ());
      discrete_of = Some [ "spatial" ];
      requires_parametric = true;
      doc = "The spatial mode theory with discrete coreflector";
    };
    {
      default with
      name = [ "functor" ];
      flag = "functor";
      install = Functor.install (module Functor.Ordinary : Functor.Variant);
      doc = "The functor mode theory";
    };
    {
      default with
      name = [ "discrete"; "functor" ];
      flag = "discrete-functor";
      install = (fun () -> Functor.install (module Functor.Discrete () : Functor.Variant) ());
      discrete_of = Some [ "functor" ];
      requires_parametric = true;
      doc = "The functor mode theory with discrete domain mode";
    };
    {
      default with
      name = [ "composable"; "functors" ];
      flag = "composable-functors";
      install = Composable_functors.install;
      doc = "The composable functors mode theory";
    };
    {
      default with
      name = [ "transformation" ];
      flag = "transformation";
      install = Transformation.install;
      doc = "The transformation mode theory (a single 2-cell ○ ⇒ ▱)";
    };
    {
      default with
      name = [ "composable"; "transformations" ];
      flag = "composable-transformations";
      install = Composable_transformations.install;
      doc = "The composable transformations mode theory (2-cells ○ ⇒ ▱ ⇒ ▹)";
    };
    {
      default with
      name = [ "interchange" ];
      flag = "interchange";
      install = Interchange.install;
      doc = "The interchange mode theory (2-cells ▹ ⇒ ◃ and ▸ ⇒ ◂ satisfying interchange)";
    };
    {
      default with
      name = [ "adjunction" ];
      flag = "adjunction";
      install = Adjunction.install (module Adjunction.Ordinary : Adjunction.Variant);
      doc = "The adjunction mode theory (a non-idempotent adjunction △ ⊣ □; not locally posetal)";
    };
    {
      default with
      name = [ "discrete"; "adjunction" ];
      flag = "discrete-adjunction";
      install =
        (fun () -> Adjunction.install (module Adjunction.Discrete () : Adjunction.Variant) ());
      discrete_of = Some [ "adjunction" ];
      requires_parametric = true;
      external_ok = `Any;
      doc = "The adjunction mode theory with discrete left adjoint";
    };
    {
      default with
      name = [ "coreflection" ];
      flag = "coreflection";
      install = Coreflection.install (module Coreflection.Ordinary : Coreflection.Variant);
      doc = "The coreflection mode theory";
    };
    {
      default with
      name = [ "discrete"; "coreflection" ];
      flag = "discrete-coreflection";
      install =
        (fun () -> Coreflection.install (module Coreflection.Discrete () : Coreflection.Variant) ());
      discrete_of = Some [ "coreflection" ];
      requires_parametric = true;
      external_ok = `One;
      doc = "The discrete coreflection mode theory";
    };
    {
      default with
      name = [ "left"; "factored"; "coreflection" ];
      flag = "left-factored-coreflection";
      install = Left_factored_coreflection.install;
      doc = "The left factored coreflection mode theory (a coreflection ○△ ⊣ □ with ○△ factored)";
    };
    {
      default with
      name = [ "coreflector"; "functor" ];
      flag = "coreflector-functor";
      install = Coreflector_functor.install;
      doc =
        "The coreflector functor mode theory (a functor ○ commuting with a coreflector ♭ at each end)";
    };
    {
      default with
      name = [ "guarded" ];
      flag = "guarded";
      install = Guarded.install;
      doc = "The guarded mode theory (coreflection plus a later modality ▸ on Type)";
    };
    {
      default with
      name = [ "strongly"; "guarded" ];
      flag = "strongly-guarded";
      install = Strongly_guarded.install;
      doc =
        "The strongly guarded mode theory (tconn plus a later modality ▶ with a left adjoint ◀, as in the topos of trees)";
    };
    {
      default with
      name = [ "local" ];
      flag = "local";
      install = Local.install (module Local.Ordinary : Local.Variant);
      doc = "The local geometric morphism mode theory";
    };
    {
      default with
      name = [ "discrete"; "local" ];
      flag = "discrete-local";
      install = (fun () -> Local.install (module Local.Discrete () : Local.Variant) ());
      discrete_of = Some [ "local" ];
      requires_parametric = true;
      doc = "The discrete local mode theory";
    };
    {
      default with
      name = [ "inconsistent"; "local" ];
      flag = "inconsistent-local";
      install = (fun () -> Local.install (module Local.Inconsistent () : Local.Variant) ());
      requires_parametric = true;
      (* Hidden: this variant exists only to exhibit the inconsistency that the discrete local mode theory avoids, so it is deliberately left out of the usage message. *)
      doc = "";
    };
    {
      default with
      name = [ "tconn" ];
      flag = "tconn";
      install = Tconn.install (module Tconn.Ordinary : Tconn.Variant);
      doc = "The totally connected geometric morphism mode theory";
    };
    {
      default with
      name = [ "discrete"; "tconn" ];
      flag = "discrete-tconn";
      install = (fun () -> Tconn.install (module Tconn.Discrete () : Tconn.Variant) ());
      discrete_of = Some [ "tconn" ];
      requires_parametric = true;
      external_ok = `One;
      arity_ok = `One;
      doc = "The discrete tconn mode theory";
    };
    {
      default with
      name = [ "cospatial" ];
      flag = "cospatial";
      install = Cospatial.install (module Cospatial.Ordinary : Cospatial.Variant);
      doc = "The cospatial mode theory (reflector ♯ left adjoint to coreflector ♭)";
    };
    {
      default with
      name = [ "discrete"; "cospatial" ];
      flag = "discrete-cospatial";
      install = (fun () -> Cospatial.install (module Cospatial.Discrete () : Cospatial.Variant) ());
      discrete_of = Some [ "cospatial" ];
      requires_parametric = true;
      external_ok = `One;
      arity_ok = `One;
      doc = "The cospatial mode theory with discrete coreflector";
    };
    {
      default with
      name = [ "ambiflector" ];
      flag = "ambiflector";
      install = Ambiflector.install (module Ambiflector.Ordinary : Ambiflector.Variant);
      doc = "The ambiflector mode theory (♮ is both a reflector and a coreflector)";
    };
    {
      default with
      name = [ "discrete"; "ambiflector" ];
      flag = "discrete-ambiflector";
      install =
        (fun () -> Ambiflector.install (module Ambiflector.Discrete () : Ambiflector.Variant) ());
      discrete_of = Some [ "ambiflector" ];
      requires_parametric = true;
      arity_ok = `One;
      doc = "The ambiflector mode theory with nonparametric ♮";
    };
    {
      default with
      name = [ "ambiflection" ];
      flag = "ambiflection";
      install = Ambiflection.install (module Ambiflection.Ordinary : Ambiflection.Variant);
      doc = "The ambiflection mode theory (△ and □ are each both a reflector and a coreflector)";
    };
    {
      default with
      name = [ "discrete"; "ambiflection" ];
      flag = "discrete-ambiflection";
      install =
        (fun () -> Ambiflection.install (module Ambiflection.Discrete () : Ambiflection.Variant) ());
      discrete_of = Some [ "ambiflection" ];
      requires_parametric = true;
      arity_ok = `One;
      doc = "The ambiflection mode theory with nonparametric Disc";
    };
    {
      default with
      name = [ "gwpt" ];
      flag = "gwpt";
      install = Gwpt.install (module Gwpt.Ordinary : Gwpt.Variant);
      doc = "The geometrically well-pointed topos mode theory";
    };
    {
      default with
      name = [ "discrete"; "gwpt" ];
      flag = "discrete-gwpt";
      install = (fun () -> Gwpt.install (module Gwpt.Discrete () : Gwpt.Variant) ());
      discrete_of = Some [ "gwpt" ];
      requires_parametric = true;
      external_ok = `Any;
      doc = "The discrete geometrically well-pointed topos mode theory";
    };
  ]

(* The name of the default (trivial) mode theory, which is what a source file asserts by not containing any "option modal" command. *)
let trivial = default.name
let to_string (name : name) = String.concat " " name

(* Look up a theory by name, accepting any of its aliases. *)
let find (name : name) : entry option =
  List.find_opt (fun e -> e.name = name || List.mem name e.aliases) all

(* Whether a theory is the discrete variant of another one, and so is selected by a "discrete" clause rather than by name. *)
let is_discrete (e : entry) = e.discrete_of <> None

(* Look up the discrete variant of a theory, which is what a "discrete" clause selects. *)
let find_discrete (e : entry) : entry option =
  List.find_opt (fun d -> d.discrete_of = Some e.name) all

(* Look up a theory by its command-line flag name (without the leading dash). *)
let find_flag (flag : string) : entry option = List.find_opt (fun e -> e.flag = flag) all
