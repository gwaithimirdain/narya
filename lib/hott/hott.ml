open Util
open Core

(* The fibrancy of higher observational type theory, and of the added directions of parametricity of a type theory, is defined by a bootstrap (see Bootstrap).  For common type theories we include it precompiled; for others we run it when the type theory is installed, which takes about half a second per mode. *)

(* The bootstrap of higher observational type theory alone. *)
let base = [%blob "hott.nyb"]

(* The bootstraps for higher observational type theory alone in a mode theory, indexed by the default names of its modes, in order.  Such a bootstrap mentions no modalities, so it depends only on the modes: one with modes Disc and Type, for instance, serves the theories adjunction, tconn, coreflection, local, ambiflection, and gwpt.  We include those for the mode theories used most often. *)
let modal =
  [
    ([ "Type" ], base);
    ([ "Disc"; "Type" ], [%blob "hott-disc-type.nyb"]);
    ([ "DomType"; "CodType" ], [%blob "hott-functor.nyb"]);
    ([ "DomType"; "CodType"; "Disc" ], [%blob "hott-lfc.nyb"]);
  ]

(* The bootstraps for higher observational type theory with one added internal direction of parametricity, indexed by its letter and arity: the usual letter w for arity 0, and p for arities 1 and 2. *)
let internal =
  [
    (('w', 0), [%blob "hott-w0.nyb"]);
    (('p', 1), [%blob "hott-p1.nyb"]);
    (('p', 2), [%blob "hott-p2.nyb"]);
  ]

(* The bootstraps for higher observational type theory with one added external direction of parametricity, indexed by its letter and arity and by the mode theory with its discreteness.  Unlike an internal one, an external direction needs a mode theory with a parametric locker, and its bootstrap contains the modalities of that mode theory, so it depends on it.  We include only the one for display type theory (the "dtt" setting). *)
let external_ = [ (('d', 1, [ "discrete"; "tconn" ], true), [%blob "hott-dtt.nyb"]) ]

(* The precompiled bootstrap for a type theory, if there is one.  A mode theory with several modes has a bootstrap for each of them (see Bootstrap.modes), so apart from the one for display type theory, we use one only for a mode theory with the modes it was checked in.  The bootstraps with an internal direction are checked in the trivial mode theory, but we use them in any mode theory with only the mode Type, since they don't mention its modalities.  Since the 'id' field of the fibrancy of a direction, and of bisimulations, is named after its letter, as in idp.p, a precompiled bootstrap applies only to a direction with the letter it was checked with. *)
let precompiled (options : Options.t) : string option =
  let modes = Dynarray.to_list Modal.Gennames.Defaults.modes in
  match options with
  | { directions = []; _ } -> List.assoc_opt modes modal
  | { directions = [ { arity; internal = true; letter; _ } ]; _ } when modes = [ "Type" ] ->
      List.assoc_opt (letter, arity) internal
  | { directions = [ { arity; internal = false; letter; _ } ]; theory; discrete; _ } ->
      List.assoc_opt (letter, arity, theory, List.mem letter discrete) external_
  | _ -> None

(* The command-line flag with which Narya runs as a child process bootstrapping a type theory, given in a file, writing the result to another file. *)
let child_flag = "-bootstrap-child"

(* An executable that installs bootstraps with [install] must call this before parsing its command line, to act as such a child process if it is one. *)
let child () =
  match Sys.argv with
  | [| _; flag; options; ofile |] when flag = child_flag ->
      let options : Options.t = In_channel.with_open_bin options Marshal.from_channel in
      Bootstrap.run options ofile;
      exit 0
  | _ -> ()

(* Run the bootstrap of a type theory in a child process, which keeps it apart from the state of this run.  We return the result if it succeeds, and otherwise warn with the output of the child. *)
let generate (options : Options.t) : string option =
  let options_file = Filename.temp_file "narya" ".options" in
  let ofile = Filename.temp_file "narya" ".nyb" in
  let log_file = Filename.temp_file "narya" ".log" in
  Fun.protect ~finally:(fun () ->
      List.iter
        (fun f -> try Sys.remove f with Sys_error _ -> ())
        [ options_file; ofile; log_file ])
  @@ fun () ->
  Out_channel.with_open_bin options_file (fun chan -> Marshal.to_channel chan options []);
  let null = Unix.openfile Filename.null [ O_RDONLY ] 0 in
  let log = Unix.openfile log_file [ O_WRONLY; O_TRUNC ] 0o600 in
  let pid =
    Fun.protect ~finally:(fun () ->
        Unix.close null;
        Unix.close log)
    @@ fun () ->
    Unix.create_process Sys.executable_name
      [| Sys.executable_name; child_flag; options_file; ofile |]
      null log log in
  match Unix.waitpid [] pid with
  | _, WEXITED 0 -> Some (In_channel.with_open_bin ofile In_channel.input_all)
  | _ ->
      Reporter.emit (Bootstrap_failed (In_channel.with_open_bin log_file In_channel.input_all));
      None

let install () =
  let options = Options.get () in
  let blob =
    match precompiled options with
    | Some blob -> blob
    | None -> (
        match generate options with
        | Some blob -> blob
        | None -> base
        | exception (Sys_error msg | Failure msg) ->
            Reporter.emit (Bootstrap_failed msg);
            base
        | exception Unix.Unix_error (err, fn, _) ->
            Reporter.emit (Bootstrap_failed (fn ^ ": " ^ Unix.error_message err));
            base) in
  Io.unmarshal (Istream.string blob)
