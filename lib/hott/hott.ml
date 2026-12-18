open Util
open Core

(* The fibrancy of higher observational type theory, and of the added directions of parametricity of a type theory, is defined by a bootstrap (see Bootstrap).  For common type theories we include it precompiled; for others we run it when the type theory is installed, which takes about half a second per mode. *)

(* The bootstrap of higher observational type theory alone. *)
let base = [%blob "hott.nyb"]

(* The bootstraps for higher observational type theory alone in a mode theory, indexed by its number of modes, with the names of the modes that each was checked with.  Such a bootstrap mentions no modalities, and its terms refer to modes only by their position, so it applies to any mode theory with that number of modes.  Only the names of its constants depend on the names of the modes, when there are several of them, as they are prefixed by them (see Template.at_mode), so we rename these when loading it. *)
let modal =
  [
    (1, ([ "Type" ], base));
    (2, ([ "Disc"; "Type" ], [%blob "hott-2modes.nyb"]));
    (3, ([ "DomType"; "CodType"; "Disc" ], [%blob "hott-3modes.nyb"]));
  ]

(* The bootstraps for higher observational type theory with one added internal direction of parametricity, with the usual letter w for arity 0 and p for arities 1 and 2.  Like those without added directions, they mention no modalities, so they depend only on the number of modes, and which of them are discrete for the direction, whose copies of the bootstrap omit its parts (see Bootstrap.sources).  So they are indexed by the letter and arity of the direction and the discreteness of each mode, with the names of the modes that each was checked with.  We include those for one mode, and for two modes of which none or the first is discrete, as in the discrete versions of the two-mode theories. *)
let internal =
  let one = [ "Type" ] and two = [ "Disc"; "Type" ] in
  [
    (('w', 0, [ false ]), (one, [%blob "hott-w0.nyb"]));
    (('p', 1, [ false ]), (one, [%blob "hott-p1.nyb"]));
    (('p', 2, [ false ]), (one, [%blob "hott-p2.nyb"]));
    (('w', 0, [ false; false ]), (two, [%blob "hott-w0-2modes.nyb"]));
    (('p', 1, [ false; false ]), (two, [%blob "hott-p1-2modes.nyb"]));
    (('p', 2, [ false; false ]), (two, [%blob "hott-p2-2modes.nyb"]));
    (('w', 0, [ true; false ]), (two, [%blob "hott-w0-2modes-discrete.nyb"]));
    (('p', 1, [ true; false ]), (two, [%blob "hott-p1-2modes-discrete.nyb"]));
    (('p', 2, [ true; false ]), (two, [%blob "hott-p2-2modes-discrete.nyb"]));
  ]

(* The bootstraps for higher observational type theory with one added external direction of parametricity, discrete for it, indexed by its letter and arity, with the mode theories they apply to and the names of the modes they were checked with.  Unlike an internal one, an external direction needs a mode theory with a parametric locker, whose generating modalities and 2-cells appear in the bootstrap.  These are referred to by their position, and the two-mode theories with a parametric locker all generate those of the locker first and in the same order, so that they get the same bootstrap.  We include only the one for display type theory (the "dtt" setting). *)
let external_ =
  [
    ( ('d', 1),
      ( [
          [ "discrete"; "adjunction" ];
          [ "discrete"; "gwpt" ];
          [ "discrete"; "tconn" ];
          [ "discrete"; "coreflection" ];
        ],
        ([ "Disc"; "Type" ], [%blob "hott-dtt.nyb"]) ) );
  ]

(* The precompiled bootstrap for a type theory, if there is one, with the names of the modes it was checked with, if they may differ from the default names of those of the type theory.  A mode theory with several modes has a bootstrap for each of them (see Bootstrap.modes), so apart from the one for display type theory, we use one only for a mode theory with as many modes as it was checked in, and with an internal direction, also with the same ones discrete for it.  Since the 'id' field of the fibrancy of a direction, and of bisimulations, is named after its letter, as in idp.p, a precompiled bootstrap applies only to a direction with the letter it was checked with. *)
let precompiled (options : Options.t) : (string * string list option) option =
  let nmodes = Dynarray.length Modal.Gennames.Defaults.modes in
  match options with
  | { directions = []; _ } ->
      Option.map (fun (names, blob) -> (blob, Some names)) (List.assoc_opt nmodes modal)
  | { directions = [ { arity; internal = true; letter; _ } ]; _ } ->
      let discrete = List.map snd (Bootstrap.modes ()) in
      Option.map
        (fun (names, blob) -> (blob, Some names))
        (List.assoc_opt (letter, arity, discrete) internal)
  | { directions = [ { arity; internal = false; letter; _ } ]; theory; discrete; _ }
    when List.mem letter discrete -> (
      match List.assoc_opt (letter, arity) external_ with
      | Some (theories, (names, blob)) when List.mem theory theories -> Some (blob, Some names)
      | _ -> None)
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
  (* If the bootstrap can't be generated, we fall back to that of higher observational type theory alone in a mode theory with the same number of modes, if there is one. *)
  let fallback () =
    Option.value ~default:(base, None) (precompiled { options with directions = [] }) in
  let blob, names =
    match precompiled options with
    | Some x -> x
    | None -> (
        match generate options with
        | Some blob -> (blob, None)
        | None -> fallback ()
        | exception (Sys_error msg | Failure msg) ->
            Reporter.emit (Bootstrap_failed msg);
            fallback ()
        | exception Unix.Unix_error (err, fn, _) ->
            Reporter.emit (Bootstrap_failed (fn ^ ": " ^ Unix.error_message err));
            fallback ()) in
  let trie = Io.unmarshal (Istream.string blob) in
  (* Rename the prefixes of the names of the constants from the names of the modes that the bootstrap was checked with to their default names in this mode theory, which the caller renames further to those in force. *)
  match names with
  | None -> trie
  | Some names ->
      Parser.Scope.rename_prefixes
        (List.combine names (Dynarray.to_list Modal.Gennames.Defaults.modes))
        trie
