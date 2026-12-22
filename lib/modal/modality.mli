open Asai.Range
open Util
open Signatures
open Dim
open Category

type ('a, 'm, 'b) gen

module Gen : sig
  include Quiver with module Obj = Mode and type ('a, 'm, 'b) t = ('a, 'm, 'b) gen

  type all_wrapped = Wrap : ('src, 'morphism, 'tgt) gen -> all_wrapped

  (* The generators with a given name, among some names. *)
  val with_name : Gennames.t -> string -> all_wrapped list
end

(* How transparent a modality is, i.e. what can be matched against inside a window annotated with it.  See modality.ml for the meanings of the values, which are linearly ordered.  Each generating modality has a default transparency given by its mode theory, as part of its [Generator], which the user's overrides can replace with [override_transparencies]; that of a composite is computed from those. *)
type transparency = [ `None | `Singleton | `Nonrecursive | `Finitary | `Any ]

module type Generator = sig
  type src
  type tgt

  val src : src Mode.t
  val tgt : tgt Mode.t

  (* The default name of the generator. *)
  val name : string

  (* The default transparency of this generator.  It may depend on other options, such as whether parametricity is internal, so a mode theory should only compute it once those are set, i.e. when the theory is installed. *)
  val transparency : transparency

  (* Which directions this generator forbids parametricity in *)
  val nonparametric : D.wrapped
end

module type Generated = sig
  module G : Generator

  type t

  val modality : (G.src, t, G.tgt) gen
end

module Generate : functor (G : Generator) -> Generated with module G := G

(* The index of a generator, for specifying it as renameable in Gennames.slots. *)
val gen_slot : ('a, 'm, 'b) gen -> int

type ('src, 'tgt) gen_wrapped = Wrap : ('src, 'morphism, 'tgt) Gen.t -> ('src, 'tgt) gen_wrapped

include module type of Path.Make (Gen)
module Map : MAP3_MAKER with module Key := Path.Make(Gen)

(* A modality with any source and target. *)
type any = Any : ('a, 'm, 'b) t -> any

val equal_any : any -> any -> bool

module type Theory = sig
  val tangible : ('a, 'm, 'b) t -> bool

  (* Reduce a modality to an isomorphic normal form; the default is to leave it alone.  Transparency is computed from this, so that a generating factor which the theory's isomorphisms cancel doesn't restrict what can be matched under the composite. *)
  val normalize : ('a, 'm, 'b) t -> ('a, 'b) wrapped
end

val choose_theory : (module Theory) -> unit
val tangible : ('a, 'm, 'b) t -> bool
val string_of_transparency : transparency -> string
val transparency_of_string : string -> transparency option
val override_transparencies : (Gen.all_wrapped * transparency) list -> unit

(* The name of a generating modality, possibly qualified by the names of its source and target modes, to distinguish it from others with the same name.  Unqualified, it denotes all the generating modalities with that name. *)
type gen_name = { name : string; modes : (string * string) option }

val string_of_gen_name : gen_name -> string
val gens_of_name : Gennames.t -> gen_name -> Gen.all_wrapped list
val qualified_gen_name : Gennames.t -> Gen.all_wrapped -> gen_name
val conflicting_names : Gennames.t -> string list
val transparency : ('a, 'm, 'b) t -> transparency

module Cube : (F : Signatures.Fam3) -> sig
  module Parent : sig
    type ('a, 'm, 'b) modality_t = ('a, 'm, 'b) t
  end

  type (_, _, _, _) t =
    | Modal :
        ('dom, 'modality, 'mode) Parent.modality_t * ('n, ('dom, 'a, 'b) F.t) Dim.CubeOf.t
        -> ('n, 'mode, 'a, 'b) t
end

(* The ways of writing a modality as a prefix (applied first) followed by a rest, with the evidence that they compose to it, from the empty prefix to the whole modality. *)
type (_, _, _) split =
  | Split : ('a, 'p, 'x) t * ('x, 'r, 'b) t * ('a, 'p, 'x, 'r, 'b, 'm) comp -> ('a, 'm, 'b) split

val splits : ('a, 'm, 'b) t -> ('a, 'm, 'b) split list
val compare_id : ('x, 'm, 'y) t -> ('m * 'y, 'x id * 'x) Eq.compare
val one_char : unit -> bool

(* *)
val name : ('a, 'm, 'b) t -> string list

val of_name_tgt :
  'a Mode.t ->
  string located list ->
  ( 'a src_wrapped,
    [ `Not_found of string located
    | `Wrong_tgt of Mode.wrapped list * string located * Mode.wrapped ] )
  result

val of_name_src :
  string located list ->
  'a Mode.t ->
  ( 'a tgt_wrapped,
    [ `Not_found of string located
    | `Wrong_src of Mode.wrapped list * string located * Mode.wrapped ] )
  result

(* How identity modalities are displayed by [to_string], which no other modality can be named. *)
val identity_name : string
val to_string : ('a, 'm, 'b) t -> string

val of_name_any :
  string located list -> (any list, [ `Not_found of string located | `Noncomposing ]) result

val split_names : string located list -> string located list
val equal_names : string located list -> string located list -> bool

val compare_name :
  string located list ->
  ('x, 'm, 'y) t ->
  ( unit,
    [ `Unequal of 'y src_wrapped
    | `Not_found of string located
    | `Wrong_tgt of Mode.wrapped list * string located * Mode.wrapped ] )
  result

type ('x, 'm, 'y, 'a, 'b) filter_dim

type (_, _, _, _) has_filter =
  | Has_filter : ('x, 'm, 'y, 'a, 'b) filter_dim -> ('x, 'm, 'y, 'b) has_filter

val filter : ('x, 'm, 'y) t -> 'b D.t -> ('x, 'm, 'y, 'b) has_filter

val filter_uniq :
  ('x, 'm, 'y, 'a1, 'b) filter_dim -> ('x, 'm, 'y, 'a2, 'b) filter_dim -> ('a1, 'a2) Eq.t

val filter_dim_modes :
  ('x, 'm, 'y, 'a, 'b) filter_dim -> ('x2, 'm, 'y2) t -> ('x, 'x2) Eq.t * ('y, 'y2) Eq.t

val filter_modality : ('x, 'm, 'y, 'a, 'b) filter_dim -> ('x, 'm, 'y) t
val filtered : 'b D.t -> ('x, 'm, 'y, 'a, 'b) filter_dim -> 'a D.t
val filter_id : 'mode Mode.t -> 'a D.t -> ('mode, 'mode id, 'mode, 'a, 'a) filter_dim
val eq_of_filter_id : ('mode, 'mode id, 'mode, 'a, 'b) filter_dim -> ('a, 'b) Eq.t
val filter_zero : ('x, 'm, 'y) t -> ('x, 'm, 'y, D.zero, D.zero) filter_dim

val filter_plus :
  ('a, 'c, 'ac) D.plus ->
  ('b, 'd, 'bd) D.plus ->
  ('x, 'm, 'y, 'a, 'b) filter_dim ->
  ('x, 'm, 'y, 'c, 'd) filter_dim ->
  ('x, 'm, 'y, 'ac, 'bd) filter_dim

type (_, _, _, _, _, _) filter_of_plus =
  | Filter_of_plus :
      ('a, 'c, 'ac) D.plus * ('x, 'm, 'y, 'a, 'b) filter_dim * ('x, 'm, 'y, 'c, 'd) filter_dim
      -> ('x, 'm, 'y, 'b, 'd, 'ac) filter_of_plus

val filter_of_plus :
  ('b, 'd, 'bd) D.plus ->
  ('x, 'm, 'y, 'ac, 'bd) filter_dim ->
  ('x, 'm, 'y, 'b, 'd, 'ac) filter_of_plus

type (_, _, _, _, _) filter_sface =
  | Filter_sface :
      ('d, 'a) sface * ('x, 'm, 'y, 'd, 'c) filter_dim
      -> ('x, 'm, 'y, 'a, 'c) filter_sface

val filter_sface :
  ('x, 'm, 'y, 'a, 'b) filter_dim -> ('c, 'b) sface -> ('x, 'm, 'y, 'a, 'c) filter_sface

type (_, _, _, _, _) filter_deg =
  | Filter_deg : ('d, 'a) deg * ('x, 'm, 'y, 'd, 'c) filter_dim -> ('x, 'm, 'y, 'a, 'c) filter_deg

val filter_deg : ('x, 'm, 'y, 'a, 'b) filter_dim -> ('c, 'b) deg -> ('x, 'm, 'y, 'a, 'c) filter_deg

type (_, _, _, _, _) filter_op =
  | Filter_op : ('d, 'a) op * ('x, 'm, 'y, 'd, 'c) filter_dim -> ('x, 'm, 'y, 'a, 'c) filter_op

val filter_op : ('x, 'm, 'y, 'a, 'b) filter_dim -> ('c, 'b) op -> ('x, 'm, 'y, 'a, 'c) filter_op

type (_, _, _, _, _) filter_perm =
  | Filter_perm :
      ('d, 'a) perm * ('x, 'm, 'y, 'd, 'c) filter_dim
      -> ('x, 'm, 'y, 'a, 'c) filter_perm

val filter_perm :
  ('x, 'm, 'y, 'a, 'b) filter_dim -> ('c, 'b) perm -> ('x, 'm, 'y, 'a, 'c) filter_perm

type (_, _, _, _, _) pface_filter =
  | Pface_filter :
      ('x, 'm, 'y, 'c, 'd) filter_dim * ('d, 'b) pface
      -> ('x, 'm, 'y, 'b, 'c) pface_filter

val pface_filter :
  'b D.t -> ('c, 'a) pface -> ('x, 'm, 'y, 'a, 'b) filter_dim -> ('x, 'm, 'y, 'b, 'c) pface_filter

val deg_of_filter : 'b D.t -> ('x, 'm, 'y, 'a, 'b) filter_dim -> ('b, 'a) deg
val filter_is_trivial : 'b D.t -> ('x, 'm, 'y, 'a, 'b) filter_dim -> ('a, 'b) Eq.t option
val sface_of_filter : 'b D.t -> ('x, 'm, 'y, 'a, 'b) filter_dim -> ('a, 'b) opt_sface

val filter_comp :
  ('x, 'm, 'y, 'n, 'z, 'nm) comp ->
  ('y, 'n, 'z, 'b, 'c) filter_dim ->
  ('x, 'm, 'y, 'a, 'b) filter_dim ->
  ('x, 'nm, 'z, 'a, 'c) filter_dim
