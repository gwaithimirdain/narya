open Bwd
open Util
open Modal
open Tctx
open Term
open Origin

type 'mode definition_args = {
  mode : 'mode Mode.t;
  ty : ('mode, 'mode emp, kinetic) term;
  tm : [ `Axiom | `Defined of ('mode, 'mode emp, potential) term ];
  recursion : Recursion.summary option;
}

type definition = Definition : 'mode definition_args -> definition

val register_invalidator : (unit -> unit) -> unit
val find_const : Constant.t -> definition
val find_meta : ('mode, 'a, 'b, 's) Meta.t -> ('mode, 'a, 'b, 's) Metadef.t
val meta_name : ?owner_name:(Constant.t -> string) -> ('mode, 'a, 'b, 's) Meta.t -> string
val with_owner_of : ('mode, 'a, 'b, 's) Meta.t -> (unit -> 'x) -> 'x

type find_hole =
  | Found_hole : {
      meta : ('mode, 'a, 'b, 's) Meta.t;
      instant : Instant.t;
      termctx : ('mode, 'a, 'b) termctx;
      ty : ('mode, 'b, kinetic) term;
      status : ('mode, 'b, 's) Status.status;
      vars : (string option, 'a) Bwv.t;
      li : No.interval;
      ri : No.interval;
      stops : Raw.hole_stops;
      beingdefined : unit Constant.Map.t;
    }
      -> find_hole

val find_hole : int -> find_hole
val all_holes : unit -> find_hole Bwd.t
val to_channel_origin : Out_channel.t -> Origin.t -> Marshal.extern_flags list -> unit

type origin_entry

val find_file : File.t -> origin_entry
val add_file : File.t -> origin_entry -> unit
val from_istream_origin : (File.t -> File.t) -> Istream.t -> Origin.t -> origin_entry
val add : Constant.t -> definition -> unit

val set :
  Constant.t ->
  'mode Mode.t ->
  ?recursion:Recursion.summary ->
  ('mode, 'mode emp, potential) term ->
  unit

val find_summary : Recursion.entity -> Recursion.summary option
val set_recursion : Recursion.entity -> Recursion.summary -> unit
val add_error : Constant.t -> Reporter.Code.t -> unit

val add_meta :
  ?local:string ->
  ('mode, 'a, 'b, 's) Meta.t ->
  termctx:('mode, 'a, 'b) termctx ->
  ty:('mode, 'b, kinetic) term ->
  tm:[ `Defined of ('mode, 'b, 's) term | `Axiom ] ->
  energy:'s energy ->
  unit

val add_meta_error : ('mode, 'a, 'b, 's) Meta.t -> Reporter.Code.t -> unit

val set_meta :
  ('mode, 'a, 'b, 's) Meta.t ->
  ?termctx:('mode, 'a, 'b) termctx ->
  ?recursion:Recursion.summary ->
  ('mode, 'b, 's) term ->
  unit

val unsolved_holes : unit -> int
val current_unsolved_holes : unit -> int
val notify_holes : unit -> unit

(* *)
val run_command :
  holes_allowed:(unit, string) Result.t ->
  (unit -> int option * (int -> Reporter.Code.t option)) ->
  int option * (int * int * int) list

val run_command_then_undo :
  holes_allowed:(unit, string) Result.t ->
  (unit -> int option * (int -> Reporter.Code.t option)) ->
  int option * (int * int * int) list

val rewind_command :
  holes_allowed:(unit, string) Result.t ->
  Instant.t ->
  (unit -> int option * (int -> Reporter.Code.t option)) ->
  int option * (int * int * int) list

val rewind_command_then_undo :
  holes_allowed:(unit, string) Result.t ->
  Instant.t ->
  (unit -> int option * (int -> Reporter.Code.t option)) ->
  int option * (int * int * int) list

val run : (unit -> 'a) -> 'a

val add_hole :
  ('mode, 'a, 'b, 's) Meta.t ->
  Asai.Range.t ->
  vars:(string option, 'a) Bwv.t ->
  termctx:('mode, 'a, 'b) termctx ->
  ty:('mode, 'b, kinetic) term ->
  status:('mode, 'b, 's) Status.status ->
  li:No.interval ->
  ri:No.interval ->
  stops:Raw.hole_stops ->
  unit

val with_definition :
  Constant.t ->
  'mode Mode.t ->
  [ `Axiom | `Defined of ('mode, 'mode emp, potential) term ] ->
  (unit -> 'a) ->
  'a

val with_meta_definition : ('mode, 'a, 'b, 's) Meta.t -> ('mode, 'b, 's) term -> (unit -> 'x) -> 'x
