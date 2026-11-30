open Util
open Tbwd
open Dim
open Core
open Tctx
open Term
open Modal

type 'n t
type wrapped = Wrap : 'n t -> wrapped

val empty : 'mode Mode.t -> 'mode emp t
val empty_unknown : 'mode emp t
val mode : 'n t -> Mode.wrapped option
val remove : 'b t -> ('a, 'modality, 'n, 'b) insert -> 'a t
val split : 'ab t -> ('x, 'b, 'y, 'a, 'z, 'ab) Tctx.comp -> 'a t
val permute : ('a, 'b) permute -> 'b t -> 'a t

(* The variables bound by one argument of a constructor in a match branch, as they are to be displayed: either a single (cube) variable, or a cube of variables naming all the faces of its boundary. *)
type pattern_var =
  | Cube_var : string -> pattern_var
  | Boundary_var : [ `Explicit | `Implicit ] * ('n, string) gvariables -> pattern_var
  | Implicit_var : string -> pattern_var
  | Hidden_var : string -> pattern_var

val add_match_vars :
  'a t ->
  ('n, 'mode, 'annotations, 'mode, 'mode, 'b, 'mode) VarAnnotate.fwd_t ->
  ('mode, 'b, 'mode, 'a, unit, 'ab) Tctx.bcomp ->
  'ab t * pattern_var list

val lookup : 'n t -> ('mode, 'n) index -> string list
val bound : 'n t -> string -> bool
val is_used : 'n t -> string -> bool
val reserve : string list -> 'n t -> 'n t
val hide : string list -> 'n t -> 'n t
val lookup_field : 'n t -> ('mode, 'n) index -> string -> string list option
val add_cube : 'n D.t -> 'b t -> binder_name -> string * ('b, ('m, 'n) dim_entry) snoc t

val add_fields :
  'n D.t -> 'b t -> string list -> (('b, ('m, 'n) dim_entry) snoc t * string list) option

val add : 'b t -> 'n variables -> ('n, string) gvariables * ('b, ('m, 'n) dim_entry) snoc t

val add_strings :
  'b t -> ('n, string) gvariables -> ('n, string) gvariables * ('b, ('m, 'n) dim_entry) snoc t

val add_full :
  'b t -> 'mn variables -> ('mn, string) gvariables * ('b, ('modality, 'mn) dim_entry) snoc t

val add_lock : 'a t -> ('a, 'mode, 'modality, 'dom, 'am) plus_lock -> 'am t
val add_gen_lock : 'a t -> ('dom, 'g, 'cod) Modality.gen -> ('a, 'g lock_entry) snoc t
val of_ctx : ('mode, 'a, 'b) Ctx.t -> 'b t
val degenerate : 'r D.t -> ('r, 'b, 'kb, 'mode) plusmap -> 'b t -> 'kb t

type uniquified_vars

val of_uniquified_vars : ?mode:'mode Mode.t -> uniquified_vars -> 'mode emp t

val uniquify_vars :
  (binder_name, 'a) Bwv.t -> (string * [ `Original | `Renamed ], 'a) Bwv.t * uniquified_vars

val add_alias : 'b t -> string -> ('mode, 'a, 's) term -> 'b t
val alias_name : 'b t -> ('mode, 'x, 'a, 's) Meta.t -> string option

val unsafe_add :
  'b t ->
  ('n, string) gvariables ->
  (string, string) Abwd.t ->
  ('b, ('modality, 'n) dim_entry) snoc t

type _ named_term = Named : 'a t * ('mode, 'a, kinetic) term -> 'mode named_term
