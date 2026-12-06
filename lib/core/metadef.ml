(* This module should not be opened, but used qualified. *)

open Util
open Term
open Status

(* Holes also store their status, vars, tightness intervals, and ending tokens so we can tell whether a term would parse to replace them.  They also store the set of constants that were being defined when the hole was created, so that when the hole is solved, occurrences of those constants in the solution can be detected as recursive.  Note that a 'status' contains a functional value, so a 'holedata' cannot be marshaled. *)
type ('mode, 'a, 'b, 's) hole = {
  status : ('mode, 'b, 's) status;
  vars : (string option, 'a) Bwv.t;
  li : No.interval;
  ri : No.interval;
  stops : Raw.hole_stops;
  beingdefined : unit Constant.Map.t;
}

type ('mode, 'a, 'b, 's) t = {
  energy : 's energy;
  tm : [ `Defined of ('mode, 'b, 's) term | `Axiom | `Undefined ];
  (* If a metavariable were "lifted" to top level with pi-types, then its type would be the pi-type over its context of the type in that context.  We instead store them separately without doing the lifting. *)
  termctx : ('mode, 'a, 'b) termctx;
  ty : ('mode, 'b, kinetic) term;
  (* The edges out of the metavariable in the occurrence graph (see Recursion), once its definition has been checked; until then (e.g. for an unsolved hole), it is unknown. *)
  recursion : Recursion.summary option;
  (* For display purposes only, the constant in whose definition the metavariable was created (its "owner"), if any.  This is used to name a defined metavariable, and is remembered by a hole so that the metavariables created when solving it have the same owner. *)
  owner : Constant.t option;
  (* The name of the variable that a defined metavariable was bound to, if any; when it has an owner, this name has been made unique among the metavariables of that owner by adding primes (see Meta.local_name). *)
  local : string option;
}

(* Define or redefine a metavariable, recording the edges out of it in the occurrence graph if they are supplied. *)
let define : type mode a b s.
    ?recursion:Recursion.summary -> (mode, b, s) term -> (mode, a, b, s) t -> (mode, a, b, s) t =
 fun ?recursion tm m ->
  {
    m with
    tm = `Defined tm;
    recursion =
      (match recursion with
      | Some _ -> recursion
      | None -> m.recursion);
  }
