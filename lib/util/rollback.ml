(* Global mutable state that can be restored if an operation changing it fails partway through.  This is for state that is set once per run, such as the installed mode theory, but whose setting can fail with a user error after some of it has been changed: in interactive mode the user can then correct the error and try again, which must start from the state as it was before the failed attempt.

   Each piece of such state registers a "saver", which records its current value and returns a function that restores it.  [protect f] runs [f], and if it raises an exception, restores all the registered state to what it was when [f] started before re-raising the exception. *)

let savers : (unit -> unit -> unit) list ref = ref []
let register (save : unit -> unit -> unit) : unit = savers := save :: !savers

(* A reference whose value is restored by [protect].  Use it in place of [ref] for global state of the kind described above. *)
let ref (x : 'a) : 'a ref =
  let r = Stdlib.ref x in
  register (fun () ->
      let v = !r in
      fun () -> r := v);
  r

let protect (f : unit -> 'a) : 'a =
  let registered = !savers in
  let restores = List.map (fun save -> save ()) registered in
  try f ()
  with e ->
    let bt = Printexc.get_raw_backtrace () in
    List.iter (fun restore -> restore ()) restores;
    (* State registered during [f], such as the references of modules created by functor applications, is forgotten with the rest of what [f] did. *)
    savers := registered;
    Printexc.raise_with_backtrace e bt

(* Register a dynamic array, whose contents are restored by [protect]. *)
let dynarray (d : 'a Dynarray.t) : 'a Dynarray.t =
  register (fun () ->
      let saved = Dynarray.copy d in
      fun () ->
        Dynarray.clear d;
        Dynarray.append d saved);
  d
