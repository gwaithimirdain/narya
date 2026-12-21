open Bwd
open Util
open Core
open Origin
open Reporter
open Parser
open PPrint
open Print
module Trie = Yuujinchou.Trie

(* Execution of files (and strings), including marshaling and unmarshaling, and managing file identifiers and imports. *)

(* Compiled files are tagged with the git hash of the commit, so they will only be loaded by Narya built from the exact same commit.  This is overkill, since most commits don't change the marshaling format; but it guarantees automatically that we never try to load a file that has a different marshaling format, thereby avoiding segmentation faults.  A version of -1 means that we don't know our git commit, and therefore we never load or save compiled files. *)
let __COMPILE_VERSION__ =
  Option.value ~default:(-1) (int_of_string_opt ("0x" ^ [%blob "version.txt"]))

(* We decide whether a compiled file, or a file already loaded in this run, is up to date by comparing digests of the contents of source files, rather than their modification times, which can be misleading: files can be copied or unpacked with their modification times preserved, and a filesystem may record them too coarsely to distinguish a compilation from an edit made just after it.  Reading a file follows symlinks, so a file loaded through a symlink is modified when its target is.

   To avoid hashing a file again every time it's imported, we cache the digests during each outermost load (see load_file).  A file is very unlikely to change during that time, and if it does, the digest we record is the one we saw first, so the change will be noticed later. *)
let digests : (FilePath.filename, Digest.t) Hashtbl.t = Hashtbl.create 20

(* The digest of a source file, or None if it can't be read. *)
let source_digest file =
  match Hashtbl.find_opt digests file with
  | Some d -> Some d
  | None -> (
      match Digest.file file with
      | d ->
          Hashtbl.replace digests file d;
          Some d
      | exception Sys_error _ -> None)

(* Sets of filenames, used to add each file only once to the transitive imports of a file. *)
module Filenames = Set.Make (String)
module Filename_map = Map.Make (String)

(* Normalize a file path, relative to a given directory, to a reduced absolute one, so we can use it as a hashtable key.  Symlinks are not resolved: a file loaded through a symlink is identified by the path of the symlink, has its compiled version stored next to the symlink, and resolves its imports relative to the symlink's directory.  Consistently with this, ".." is reduced lexically, so that "a/c/../b.ny" is the same file as "a/b.ny" even if "a/c" is a symlink. *)
let normalize_filename cwd filename =
  let filename =
    if FilePath.is_relative filename then FilePath.make_absolute cwd filename else filename in
  FilePath.reduce ~no_symlink:true filename

(* This state module is for data that gets restarted when loading a new file. *)
module Loadstate = struct
  type t = {
    (* The current directory.  Used for making filenames absolute. *)
    cwd : FilePath.filename;
    (* All files whose loading is currently in progress, i.e. the path of imports that led us to the current file.  Used to check for circular imports. *)
    parents : FilePath.filename Bwd.t;
    (* All the files imported so far by the current file, *transitively* (that is, files it imports, and files *they* import, etc.).  Stored in compiled files to ensure they are recompiled whenever any dependencies change, and for linking purposes. *)
    imports : (File.t * FilePath.filename) Bwd.t;
    (* The filenames in imports, so that we add each file only once however many import paths reach it.  We record this as a set to avoid duplicates, but we also keep the above list to maintain the order in which the files were loaded. *)
    imported : Filenames.t;
    (* Whether the current file has performed any effectual actions like 'echo'.  Stored in compiled files to produce a warning. *)
    actions : bool;
    (* A description of the current source, for error messages about conflicting options. *)
    source : string;
    (* Whether the current source is a file, and if so whether it was given on the command line or imported by another source, which determines what it may inherit if it has no "option" command (see fix_source_options). *)
    file_role : [ `Top | `Imported ] option;
    (* Whether the current file, having no "option" command, inherited non-default options from the command line or the file importing it, which is deprecated.  Stored in compiled files to repeat the deprecation warning whenever they're loaded. *)
    inherited_options : bool;
  }
end

module Loading = struct
  include State.Make (Loadstate)

  (* Add files to the transitive imports of the current file, skipping those that are already there. *)
  let add_imports more =
    modify (fun s ->
        Bwd.fold_left
          (fun (s : Loadstate.t) ((_, f) as x) ->
            if Filenames.mem f s.imported then s
            else { s with imports = Snoc (s.imports, x); imported = Filenames.add f s.imported })
          s more)

  let run ~init f =
    run ~init @@ fun () ->
    try f ()
    with effect Parser.Command.Chdir dir, k ->
      let cwd = FilePath.make_absolute (get ()).cwd dir in
      modify (fun s -> { s with cwd });
      Effect.Deep.continue k cwd
end

let () =
  Loading.register_printer (function
    | `Get -> Some "unhandled Loading.get effect"
    | `Set _ -> Some "unhandled Loading.set effect")

(* This reader module is for data that's supplied by the executable, mostly from the command-line, and doesn't change. *)
module FlagData = struct
  type t = {
    (* The type theory options specified by command-line flags, if any were given.  Like an "option" command, they specify a complete set of options, the ones they don't mention taking their default values.  So any source that specifies the options must specify the same ones; the flags determine the type theory only when no source does, as with -e, stdin, or interactive mode. *)
    cmdline : Options.t option;
    (* Callback to maybe install the HOTT bootstrap. *)
    install_hott : unit -> Scope.trie;
    (* Enter the type theory in force in the current source, with the names it gives to the generators of the mode theory, adding to its scope the parts of the theory that it sees, such as the universe notations. *)
    enter : Modal.Gennames.t -> unit;
    (* Load files from source only (not compiled versions). *)
    source_only : bool;
    (* Don't write compiled versions of files to disk. *)
    no_write_compiled : bool;
    (* All the filenames given explicitly on the command line. *)
    top_files : string list;
    (* Whether to reformat explicitly-loaded files *)
    reformat : bool;
  }
end

module Flags = Algaeff.Reader.Make (FlagData)

let () = Flags.register_printer (function `Read -> Some "unhandled Flags.read effect")

module Loaded = struct
  type data = {
    trie : Scope.trie;
    globals : Global.origin_entry;
    file : File.t;
    old_imports : (File.t * FilePath.filename) Bwd.t;
    explicit : bool;
  }

  type _ Effect.t +=
    | Add_to_files : FilePath.filename * data * Digest.t option -> unit Effect.t
    | Get_file : FilePath.filename -> (data * Digest.t option) option Effect.t
    | Add_to_scope : Scope.trie -> unit Effect.t
    | Get_scope : Scope.trie Effect.t
    | Save_files : (unit -> unit) Effect.t

  open Effect.Deep

  let run f =
    (* All the files that have been loaded so far in this run of the program, along with their export namespaces, file identifiers, files that *they* import transitively, digest of the source that was loaded, and whether they were explicitly invoked on the command line. *)
    let loaded_files : (data * Digest.t option) Filename_map.t ref = ref Filename_map.empty in
    (* The complete merged namespace of all the files explicitly given on the command line so far.  Imported into -e and -i.  We compute it lazily because if there is no -e or -i we don't need it.  (And also so that we won't try to read the flags before they're set.)  It starts as the "current" namespace, which should be the top-level one. *)
    let loaded_contents : Scope.trie Lazy.t ref = ref (Lazy.from_val (Scope.get_visible ())) in
    try f () with
    | effect Add_to_files (file, data, digest), k ->
        loaded_files := Filename_map.add file (data, digest) !loaded_files;
        continue k ()
    | effect Get_file file, k -> continue k (Filename_map.find_opt file !loaded_files)
    | effect Save_files, k ->
        let saved = !loaded_files in
        continue k (fun () -> loaded_files := saved)
    | effect Add_to_scope trie, k ->
        let old = !loaded_contents in
        loaded_contents := lazy (Scope.Mod.union ~prefix:Emp (Lazy.force old) trie);
        continue k ()
    (* Add something to the complete merged namespace. *)
    | effect Get_scope, k -> continue k (Lazy.force !loaded_contents)

  let add_to_scope trie = Effect.perform (Add_to_scope trie)
  let get_scope () = Effect.perform Get_scope
  let get_file file = Effect.perform (Get_file file)

  (* Run a callback, and if it raises an exception, forget all the files that were loaded during it. *)
  let forgetting_on_failure f =
    let restore = Effect.perform Save_files in
    try f ()
    with e ->
      let bt = Printexc.get_raw_backtrace () in
      restore ();
      Printexc.raise_with_backtrace e bt

  let add_to_files filename trie globals file old_imports explicit digest =
    Effect.perform (Add_to_files (filename, { trie; globals; file; old_imports; explicit }, digest))
end

(* The names given to the generators of the mode theory by the options in force, i.e. by the source that installed them.  A source that doesn't specify the options uses these. *)
let installed_names : Modal.Gennames.t option ref = Util.Rollback.ref None

(* The names that a source gives to the generators of the installed mode theory, by the options it specifies, or an error if they're invalid. *)
let names_of ?loc (opts : Options.t) =
  match
    Rename.make_names opts.theory opts.modes opts.modalities opts.modalcells opts.transparencies
  with
  | Ok names -> names
  | Error errs -> Reporter.fatal ?loc (Invalid_options errs)

(* A specification of the type theory with the names that it gives to the generators of the mode theory forgotten, these being specific to each source rather than part of the theory, and its transparencies keyed by the names [into] (by default, the default names) of their modalities, so that it can be compared with others whatever names they use.  It must be given the names that the specification gives, as computed by [names_of]. *)
let canonical ?(into = Modal.Gennames.default ()) (names : Modal.Gennames.t) (opts : Options.t) :
    Options.t =
  let rename m =
    match Modal.Modality.gen_index names m with
    | Some i -> into.modalities.(i)
    (* [names_of] has checked that every modality with a transparency exists. *)
    | None -> fatal (Anomaly "transparency of nonexistent modality") in
  {
    opts with
    modes = [];
    modalities = [];
    modalcells = [];
    transparencies = List.sort compare (List.map (fun (m, t) -> (rename m, t)) opts.transparencies);
  }

(* Actually install a complete set of type theory options, fixing the theory for the rest of the run, and return the names that they give to the generators of the mode theory.  This is called by Execute.fix_source_options, when the first source to end its option block does so.  Everything here is global mutable state rather than an effect handler, precisely because by this point we are already deep inside the handlers that would otherwise have had to wrap it.  The parts of the type theory that a source sees in its scope -- the universe notations, the names of the bootstrap, and the names of the generators of the mode theory -- are instead added to the scope of each source separately, by enter_theory, since sources don't inherit scope from the one that happened to install the theory.  If [check] is given, it is called with the names once they are known, and can reject the options. *)
let install_options ?(check = fun _ -> ()) loc install_hott (opts : Options.t) =
  (* Installation can fail with a user error after changing some of the global state, for instance when the user's renamings are invalid, which can only be checked once the mode theory has been generated.  So we undo whatever it changed when it fails, so that in interactive mode the user can correct the options and try again. *)
  Util.Rollback.protect @@ fun () ->
  (* This comes first because installing a mode theory can consult it: whether some of that theory's modalities preserve enough structure to be matched against depends on whether parametricity is internal or external. *)
  Dim.Dir.set
    ~hott:(if !Dim.Dir.bootstrapping then `Bootstrap else `On)
    (List.map
       (fun (d : Options.direction) ->
         ( ({
              letter = d.letter;
              names = d.names;
              internal = d.internal;
              discrete = List.mem d.letter opts.discrete;
            }
             : Dim.Dir.data),
           d.arity ))
       opts.directions);
  (match Options.Theories.find opts.theory with
  | Some e -> e.install ()
  | None ->
      Reporter.fatal ?loc
        (Invalid_options [ "unknown mode theory '" ^ Options.Theories.to_string opts.theory ^ "'" ]));
  let names = names_of ?loc opts in
  check names;
  let { transparencies; _ } : Options.t = canonical names opts in
  Modal.Modality.override_transparencies
    (List.filter_map
       (fun (m, t) ->
         Option.map (fun i -> (i, t)) (Modal.Modality.gen_index (Modal.Gennames.default ()) m))
       transparencies);
  installed_names := Some names;
  Options.set_installed opts;
  (* In a mode theory with several modes, the constants that the bootstrap defines at each mode are named with the mode's default name as a prefix (see Template.at_mode).  We move them to its name in force, if the user has renamed it. *)
  Scope.set_theory_names
    (Scope.rename_prefixes
       (List.init (Array.length names.modes) (fun i ->
            (Dynarray.get Modal.Gennames.Defaults.modes i, names.modes.(i))))
       (install_hott ()));
  (* The bootstrap installed gives fibrancy to some of the added directions of parametricity (see Hott.install), namely those that have an 'id' field.  We warn about the others.  This doesn't apply when there is no bootstrap, as while bootstrapping and in some white-box tests. *)
  (if Fibrancy.has_id_field Dim.Dir.hott then
     match
       List.filter_map
         (fun (Dim.Dir.Wrap d) ->
           match Dim.Dir.compare d Dim.Dir.hott with
           | Eq -> None
           | Neq -> if Fibrancy.has_id_field d then None else Some (Dim.Dir.letter d))
         (Dim.Dir.all ())
     with
     | [] -> ()
     | ds -> emit ?loc (Unfibrant_directions ds));
  names

(* The options in force, in canonical form, for recording in compiled files. *)
let installed_canonical () =
  match !installed_names with
  | Some names -> canonical names (Options.get ())
  | None -> fatal (Anomaly "type theory options not yet fixed")

(* Fix the type theory options, if they haven't been fixed already, or check that they are the ones in force if they have.  This happens at the end of the option block of a source: when its "option" command is executed, or if it has none, just before the first command that depends on the type theory is parsed, or at the end of the source if there is no such command.  Then enter the theory in the source, with the names it gives to the generators of the mode theory.

   A source specifies the options with its "option" command, which specifies a complete set of them (see Core.Options).  A *file* with no "option" command ([`Omitted]) is meant to specify the default options, since a file is self-describing.  But for backwards compatibility with the deprecated command-line flags, it can still inherit other options from the flags, or from the file that imports it (which must itself have the options in force, whether by specifying them or inheriting them), with a deprecation warning.  It can't inherit them from a sibling source given earlier on the command line: that never worked, so there is nothing to be compatible with.  A string executed with -e, or input entered interactively or in ProofGeneral, with no "option" command ([`None]), specifies nothing, accepting whatever options are in force.  If no options are in force yet, the specified options become the ones in force, and must be the same as those specified by the command-line flags, if any.  If nothing is specified, the command-line flags determine the options, or failing those the defaults.

   The names that a source gives to the generators of the mode theory aren't part of the type theory, so sources that give different names can agree on the options.  Each source uses the names given by the options it specifies, or if it inherits or accepts the options in force, by those. *)
let fix_source_options ~(source : string)
    (declared :
      [ `Some of Options.t Asai.Range.located | `None | `Omitted of [ `Top | `Imported ] ]) =
  let flags = Flags.read () in
  let conflict loc other ds = fatal ?loc (Conflicting_options (source, other, ds)) in
  let inherit_options opts =
    if opts <> Options.defaults then (
      emit (Inherited_options source);
      Loading.modify (fun s -> { s with inherited_options = true })) in
  match (Options.installed (), !installed_names) with
  | Some current, Some current_names ->
      (* Check that the source agrees with the options in force, given the names that it gives, which are also those in which we report any disagreement. *)
      let agree loc opts names other =
        match
          Options.disagreements
            (canonical ~into:names names opts)
            (canonical ~into:names current_names current)
        with
        | [] -> names
        | ds -> conflict loc other ds in
      let names =
        match declared with
        | `Some declared ->
            agree declared.loc declared.value
              (names_of ?loc:declared.loc declared.value)
              "the options already in force"
        | `None -> current_names
        | `Omitted `Imported ->
            inherit_options current;
            current_names
        (* If there are command-line flags, the options in force must be the ones they specify, since everything that specified options so far had to agree with them.  Otherwise they were specified by a sibling source. *)
        | `Omitted `Top when Option.is_some flags.cmdline ->
            inherit_options current;
            current_names
        | `Omitted `Top ->
            agree None Options.defaults (Modal.Gennames.default ()) "the options already in force"
      in
      flags.enter names
  | Some _, None -> fatal (Anomaly "options installed without names")
  | None, _ -> (
      let loc, opts, cmdline =
        match (declared, flags.cmdline) with
        | `Some declared, Some cmdline -> (declared.loc, declared.value, Some cmdline)
        | `Some opts, None -> (opts.loc, opts.value, None)
        | `None, Some opts -> (None, opts, None)
        | `None, None -> (None, Options.defaults, None)
        | `Omitted _, None -> (None, Options.defaults, None)
        | `Omitted _, Some opts ->
            inherit_options opts;
            (None, opts, None) in
      (* The options specified by the source must agree with those specified by the command line.  Their transparencies can only be compared once the mode theory is installed, since they're keyed by names. *)
      let without_transparencies (o : Options.t) = { o with transparencies = [] } in
      Option.iter
        (fun cmdline ->
          match
            Options.disagreements (without_transparencies opts) (without_transparencies cmdline)
          with
          | [] -> ()
          | ds -> conflict loc "the command line" ds)
        cmdline;
      let check names =
        Option.iter
          (fun cmdline ->
            match
              Options.disagreements
                (canonical ~into:names names opts)
                (canonical ~into:names (names_of cmdline) cmdline)
            with
            | [] -> ()
            | ds -> conflict loc "the command line" ds)
          cmdline in
      match Options.validate opts with
      | Error msgs -> fatal ?loc (Invalid_options msgs)
      | Ok () -> flags.enter (install_options ~check loc flags.install_hott opts))

(* End the option block of the current source, by its "option" command, given what it specifies, or by the first command that depends on the type theory (or the end of the source), fixing the type theory or checking that the source specifies the theory already in force.  We record that it has ended only once that has succeeded, so that if it fails in interactive mode it can be tried again. *)
let end_option_block (declared : Options.t Asai.Range.located option) =
  let { source; file_role; _ } : Loadstate.t = Loading.get () in
  let declared =
    match (declared, file_role) with
    | Some ds, _ -> `Some ds
    | None, Some role -> `Omitted role
    | None, None -> `None in
  fix_source_options ~source declared;
  Versioned.set Options.state
    (`Closed
       (match declared with
       | `Some _ -> `Option
       | `None | `Omitted _ -> `Command))

(* Execute an "option" command, given the options it specifies.  Since there is only one, it fixes the type theory at once. *)
let declare_option (opts : Options.t Asai.Range.located) =
  match (Versioned.get Options.state, Origin.current (), Options.installed ()) with
  | `Open, _, _ ->
      end_option_block (Some opts);
      emit (Options_set opts.value)
  (* Interactively, if the option block was closed by commands that have all been undone (see Options.state), this "option" command is at the start, so it is accepted if it agrees with the type theory in force.  If it doesn't, restarting Narya would let it succeed, so we report that with an error of its own, which ProofGeneral can respond to by offering to restart. *)
  | `Closed `Command, Instant i, Some current when i = Instant.of_int 0 -> (
      match Options.disagreements opts.value current with
      | [] ->
          Versioned.set Options.state (`Closed `Option);
          emit (Options_set opts.value)
      | ds -> fatal ?loc:opts.loc (Options_fixed_by_undone ds))
  | `Closed _, _, _ -> fatal ?loc:opts.loc Option_not_at_start

(* How a source treats the end of its option block.  Files and strings end it at the end of the source if not before.  Interactive and ProofGeneral input arrives one command at a time, each a separate source, so its option block can only end with an "option" command or a command that depends on the type theory. *)
type block = [ `File | `String | `Interactive ]

(* What to do before parsing the next command of a source, while its option block is still open (see Parser.Command.Parse.restart_parse).  Until then we look ahead before parsing each command, and if it depends on the type theory we end the block, with no "option" command, so that the command can be parsed with the notations for the universes, which are named after the modes of the mode theory. *)
let before_theory () =
  match Versioned.get Options.state with
  | `Open -> Some (fun () -> end_option_block None)
  | `Closed _ -> None

(* Fix the type theory, if it hasn't been fixed already.  This is for when there is no input at all, and as a fallback for commands that are executed without having been parsed by a parser that ends the option block. *)
let fix_options () =
  if Option.is_none (Options.installed ()) then
    fix_source_options ~source:(Loading.get ()).source `None

(* Parse a single command entered interactively or in ProofGeneral, fixing the type theory first if the command depends on it. *)
let parse_interactive (content : string) =
  Parser.Command.parse_single ?before_theory:(before_theory ()) content

(* Written after all the marshaled values in a compiled file, so that we can tell whether a compiled file is complete before we start loading it. *)
let compiled_trailer = "\nend of narya compiled file\n"

(* Create a new temporary file in the same directory as a given file, so that it can be renamed onto that file.  Unlike Filename.temp_file, we create it with the ordinary permissions (subject to the umask), since it will become the compiled file. *)
let open_temp_file ofile =
  let rng = Random.State.make_self_init () in
  let rec go n =
    let tmpfile = Printf.sprintf "%s.%06x.tmp" ofile (Random.State.bits rng land 0xFFFFFF) in
    match
      Out_channel.open_gen [ Open_wronly; Open_creat; Open_excl; Open_binary ] 0o666 tmpfile
    with
    | chan -> (tmpfile, chan)
    (* If the name was taken, try another one. *)
    | exception (Sys_error _ as e) ->
        if n < 100 && Sys.file_exists tmpfile then go (n + 1) else raise e in
  go 0

(* Save all the definitions from a given loaded file to a compiled disk file, along with other data such as the type theory options, the digest of the source that was executed, the imported files and the digests of their sources, and the (supplied) export namespace.  We write to a temporary file and then rename it onto the compiled file, so that another run never sees a partially written compiled file, and an interrupted run doesn't leave one behind. *)
let marshal (file : File.t) (filename : FilePath.filename) (digest : Digest.t) (trie : Scope.trie) =
  if __COMPILE_VERSION__ > 0 && not (Flags.read ()).no_write_compiled then
    let ofile = FilePath.replace_extension filename "nyo" in
    let imports = (Loading.get ()).imports in
    let import_digests =
      Bwd.map
        (fun (_, ifile) ->
          match Loaded.get_file ifile with
          | Some (_, d) -> d
          | None -> fatal (Anomaly "import not loaded in marshal"))
        imports in
    try
      let tmpfile, chan = open_temp_file ofile in
      try
        (try
           Marshal.to_channel chan __COMPILE_VERSION__ [];
           Options.marshal chan (installed_canonical ());
           Marshal.to_channel chan digest [];
           Marshal.to_channel chan file [];
           Marshal.to_channel chan imports [];
           Marshal.to_channel chan import_digests [];
           Global.to_channel_origin chan (File file) [];
           Parser.Scope.to_channel chan trie [];
           Marshal.to_channel chan (Loading.get ()).actions [];
           Marshal.to_channel chan (Loading.get ()).inherited_options [];
           Out_channel.output_string chan compiled_trailer;
           (* Closing flushes the channel, which can also fail. *)
           Out_channel.close chan
         with e ->
           Out_channel.close_noerr chan;
           raise e);
        Sys.rename tmpfile ofile
      with e ->
        (try Sys.remove tmpfile with Sys_error _ -> ());
        raise e
      (* Just emit a warning if we can't write the compiled version *)
    with Sys_error _ -> emit (Cant_write_compiled_file ofile)

(* Load a file from a compiled disk file, if possible.  Returns its export namespace, or None if loading from a compiled file failed. *)
let rec unmarshal (file : File.t) (lookup : FilePath.filename -> File.t)
    (filename : FilePath.filename) =
  let ofile = FilePath.replace_extension filename "nyo" in
  (* To load a compiled file, first of all both the compiled file and its source file must exist. *)
  if FileUtil.test Is_file filename && FileUtil.test Is_file ofile then
    (* We read the whole compiled file into memory, and check that it is complete (it could have been truncated, e.g. by an older version of Narya that didn't write compiled files atomically), before unmarshaling anything from it.  Otherwise we could fail partway through after having already modified the global state.  If it isn't complete, we treat it like an outdated compiled file and load the source instead. *)
    match
      Option.bind
        (try Some (In_channel.with_open_bin ofile In_channel.input_all) with Sys_error _ -> None)
        (Istream.framed_string ~trailer:compiled_trailer)
    with
    | None -> None
    | Some chan ->
        (* We check it was compiled with the same version as us. *)
        let old_version = (Istream.unmarshal chan : int) in
        if __COMPILE_VERSION__ > 0 && old_version = __COMPILE_VERSION__ then
          (* We also check it was compiled with the same type theory options as us.  Note that these include the mode theory: a compiled file contains marshaled modalities whose representation is specific to the theory it was compiled under, so loading it under a different one would be unsound.  The options are always fixed by now, since we only load compiled files that are imported, and "import" is a command that depends on the type theory.  If they don't agree, then (unless the source has changed, which the next check catches) the source doesn't agree with them either, and loading it reports that. *)
          let options = Options.unmarshal chan in
          (* And that it was compiled from the source as it is now. *)
          let digest = (Istream.unmarshal chan : Digest.t) in
          if options <> installed_canonical () || source_digest filename <> Some digest then None
          else
            let old_file = (Istream.unmarshal chan : File.t) in
            (* Now we make sure none of the files *it* imports (transitively) have been modified since the compilation, and that they have all been compiled. *)
            let old_imports = (Istream.unmarshal chan : (File.t * FilePath.filename) Bwd.t) in
            let import_digests = (Istream.unmarshal chan : Digest.t option Bwd.t) in
            if
              Bwd.length import_digests = Bwd.length old_imports
              && Bwd.for_all2
                   (fun (_, ifile) idigest ->
                     FileUtil.test Is_file (FilePath.replace_extension ifile "nyo")
                     && idigest <> None
                     && source_digest ifile = idigest)
                   old_imports import_digests
            then (
              (* If so, we load all those files (from their compiled versions, or make sure that they were already loaded) right away.  We don't need their returned namespaces, since we aren't typechecking our compiled file.  Since the list is transitive and we load every file in it, a file that was already loaded only needs to check itself for modifications, not its imports. *)
              Mbwd.miter
                (fun [ (_, ifile) ] ->
                  let _ = load_file ~check_imports:false ifile false in
                  ())
                [ old_imports ];
              (* We create a hashtable mapping the old files to new ones. *)
              let table = Hashtbl.create 20 in
              Mbwd.miter (fun [ (i, ifile) ] -> Hashtbl.add table i (lookup ifile)) [ old_imports ];
              Hashtbl.add table old_file file;
              let find_in_table x =
                Hashtbl.find_opt table x
                <|> Anomaly "missing file identifier while unmarshaling compiled file" in
              (* Now we load the definitions from the compiled file, replacing all the old files by the new ones. *)
              let unit_entry = Global.from_istream_origin find_in_table chan (File file) in
              let trie = Parser.Scope.from_istream chan find_in_table in
              (* We check whether the compiled file had any actions, and issue a warning if so *)
              if (Istream.unmarshal chan : bool) then emit (Actions_in_compiled_file ofile);
              (* And whether it inherited its options, which it would do again if loaded from source (since the options in force are the ones it was compiled with), so we give the same deprecation warning. *)
              if (Istream.unmarshal chan : bool) then
                emit (Inherited_options (Loading.get ()).source);
              (* We return the imports with their *new* file identifiers, since they will be stored with this file and copied into the imports of any file that imports it, hence also into its compiled file.  The old identifiers are only meaningful relative to the run that compiled this file, and in the current run they could belong to different files. *)
              Some (trie, unit_entry, Bwd.map (fun (_, ifile) -> (lookup ifile, ifile)) old_imports))
            else None
        else None
  else None

(* Load a file, possibly one specified on the command line, either from source or from a compiled version.  If it was already loaded, check that the file (and its imports, unless check_imports is false) haven't been modified since then, and then add it back to Global and record it as imported. *)
and load_file ?(check_imports = true) filename top =
  if not (FilePath.check_extension filename "ny") then fatal (Invalid_filename filename);
  let filename = normalize_filename (Loading.get ()).cwd filename in
  (* An outermost load starts with a fresh cache of digests, so that it notices files modified since earlier ones. *)
  if Bwd.is_empty (Loading.get ()).parents then Hashtbl.reset digests;
  match Loaded.get_file filename with
  | Some ({ trie; globals; file; old_imports; explicit = top' }, loaded_digest) ->
      (* If we already loaded that file, first we check that neither it nor any of its imports have been modified since they were loaded. *)
      if source_digest filename <> loaded_digest then fatal (Library_modified filename);
      if check_imports then
        Bwd.iter
          (fun (_, f) ->
            match Loaded.get_file f with
            | Some (_, fdigest) -> if source_digest f <> fdigest then fatal (Library_modified f)
            | None -> ())
          old_imports;
      (* We add it back into Global, and to the 'all' namespace if it wasn't already there. *)
      Global.add_file file globals;
      if top && not top' then (
        Loaded.add_to_scope trie;
        (* Ensure that it's marked as having been loaded explicitly. *)
        Loaded.add_to_files filename trie globals file old_imports true loaded_digest);
      (* We also add it, and the files it imports, to the list of things imported by the current ambient file, since that list is supposed to be transitive.  (The other branch appends the same thing, in the same order, after loading the file.)  TODO: Should that go in execute_command Import? *)
      Loading.add_imports (Snoc (Emp, (file, filename)));
      Loading.add_imports old_imports;
      (* Return its saved export namespace. *)
      trie
  | None ->
      (* Otherwise, we have to load it.  First we check for circular dependencies. *)
      (let parents = (Loading.get ()).parents in
       if Bwd.exists (fun x -> x = filename) parents then
         fatal (Circular_import (Bwd.to_list (Snoc (parents, filename)))));
      let source = Printf.sprintf "file '%s'" (FilePath.basename filename) in
      (* We make a name for it *)
      let file = File.make (`File filename) in
      (* Now we record it as a file that was imported by the current file. *)
      Loading.add_imports (Snoc (Emp, (file, filename)));
      (* Then we load it, in its directory and with itself added to the list of parents. *)
      let rename i = (fst (Loaded.get_file i <|> Anomaly "missing file in load_file")).file in
      let trie, imports =
        Loading.run
          ~init:
            {
              cwd = FilePath.dirname filename;
              parents = Snoc ((Loading.get ()).parents, filename);
              imports = Emp;
              imported = Filenames.empty;
              actions = false;
              source;
              file_role = Some (if top then `Top else `Imported);
              inherited_options = false;
            }
        @@ fun () ->
        (* If there's a compiled version, and we aren't in source-only mode, and this file wasn't specified explicitly on the command-line, we try loading the compiled version. *)
        let trie, globals, old_imports, which, digest =
          let flags = Flags.read () in
          match
            if flags.source_only || List.mem filename flags.top_files then None
            else unmarshal file rename filename
          with
          | Some (trie, globals, old_imports) ->
              (trie, globals, old_imports, `Compiled, source_digest filename)
          | None ->
              (* If we are in source-only mode, or this file was specified explicitly on the command-line, or if unmarshal failed (e.g. the compiled file is outdated), we load it from source. *)
              if not top then emit (Loading_file filename);
              (* If reformatting is enabled, and this file was explicitly specified on the command line, create a buffer to hold its reformatting. *)
              let buf =
                if (Flags.read ()).reformat && List.mem filename flags.top_files then
                  Some (Buffer.create 100)
                else None in
              let renderer = Option.map (PPrint.ToBuffer.pretty 1.0 (Display.columns ())) buf in
              (* The digest of the source that we execute. *)
              let digest = source_digest filename in
              (* Parse and execute the file and save its exported trie and global definitions *)
              let exported, unsolved, failed =
                execute_source ~holes_allowed:top ~block:`File file ?renderer (`File filename) in
              (* We don't reformat a file that had errors, since the errors might be displayed later, referring to locations in the file as it is now. *)
              (* If we reformat the file, then afterwards its source is the reformatted one. *)
              let digest =
                match buf with
                | Some buf when not failed ->
                    (* If the reformatted version didn't change, do nothing. *)
                    let infile = open_in_bin filename in
                    let oldstr =
                      Fun.protect ~finally:(fun () -> close_in infile) @@ fun () ->
                      really_input_string infile (in_channel_length infile) in
                    if oldstr <> Buffer.contents buf then
                      try
                        let newstr = Buffer.contents buf in
                        (* Back up the original file to a new backup file name. *)
                        let bakfile, n = (filename ^ ".bak.", ref 0) in
                        while FileUtil.test Is_file (bakfile ^ string_of_int !n) do
                          n := !n + 1
                        done;
                        let bakfile = bakfile ^ string_of_int !n in
                        FileUtil.cp [ filename ] bakfile;
                        (* Overwrite the file with its reformatted version. *)
                        let outfile = open_out filename in
                        ( Fun.protect ~finally:(fun () -> close_out outfile) @@ fun () ->
                          output_string outfile newstr );
                        let digest = Digest.string newstr in
                        Hashtbl.replace digests filename digest;
                        Some digest
                        (* Ignore file errors (e.g. read-only source file) *)
                      with Sys_error _ -> digest
                    else digest
                | _ -> digest in
              (* Save the compiled version, if it contains no holes (holes contain a functional value) and no errors.  We check (bypassing the cache) that the source didn't change while we were executing it, since then we don't know which version we executed. *)
              (match digest with
              | Some d when unsolved = 0 && not failed ->
                  if (try Some (Digest.file filename) with Sys_error _ -> None) = digest then
                    marshal file filename d exported
              | _ -> ());
              (exported, Global.find_file file, (Loading.get ()).imports, `Source, digest) in
        (* Then we add it to the table of loaded files and (possibly) the content of top-level files. *)
        if not top then emit (File_loaded (filename, which));
        Loaded.add_to_files filename trie globals file old_imports top digest;
        if top then Loaded.add_to_scope trie;
        (trie, (Loading.get ()).imports) in
      (* We add the files that it imports to those of the current file, since the imports list is supposed to be transitive. *)
      Loading.add_imports imports;
      trie

(* Load an -e string or stdin. *)
and load_string ?init_visible title content =
  (* There is no caching and no change of state, since it can't be "required" from another file.  The caller specifies whether to use a special initial namespace. *)
  let file = File.make (`Other title) in
  (* While executing it, the string is the current source, for messages about its options. *)
  let parent_source = (Loading.get ()).source in
  Loading.modify (fun s -> { s with source = title; file_role = None });
  let trie, _, _ =
    Fun.protect ~finally:(fun () -> Loading.modify (fun s -> { s with source = parent_source }))
    @@ fun () ->
    execute_source ~holes_allowed:true ~block:`String ?init_visible file
      (`String { title = Some title; content }) in
  (* A string is always at top-level, so we always add it to 'all'. *)
  Loaded.add_to_scope trie;
  trie

(* Given a source (file or string), parse and execute all the commands in it, in a local scope that starts with either the supplied scope or a default one.  Also returns whether any of the commands failed. *)
and execute_source ~holes_allowed ~block ?init_visible ?renderer file (source : Asai.Range.source) =
  Origin.with_file ~holes_allowed file @@ fun () ->
  Option.iter Scope.set_visible init_visible;
  let p, src = Parser.Command.Parse.start_parse source in
  let failed = ref false in
  Reporter.try_with
    (fun () -> batch ~block renderer failed p src `None [])
    ~fatal:(fun d ->
      match d.message with
      | Quit _ ->
          let src =
            match source with
            | `File name -> Some name
            | `String { title; _ } -> title in
          Reporter.emit (Quit src)
      | _ -> fatal_diagnostic d);
  (Scope.get_export (), Global.current_unsolved_holes (), !failed)

(* Parse, execute (if requested by Flags), and reformat (if requested by Flags) all the commands in a source.  If a command fails, we report its errors and go on to the next one, recording that something failed.  The block argument says how the source treats its option block (see the type block). *)
and batch ~(block : block) renderer failed p src cdns ws =
  let restart p src = Parser.Command.Parse.restart_parse ?before_theory:(before_theory ()) p src in
  match Parser.Command.Parse.final p with
  | Eof -> (
      (* A file or string with nothing after its option block ends it at its end. *)
      if block <> `Interactive && Versioned.get Options.state = `Open then end_option_block None;
      match renderer with
      | Some render -> render (pp_ws `Cut ws)
      | None -> ())
  | Bof ws ->
      let p, src = restart p src in
      batch ~block renderer failed p src `Bof ws
  | cmd ->
      let new_cdns = Parser.Command.condense cmd in
      (* Each command is a separate scope for errors, so that the errors of one command don't affect later ones.  A failed command leaves the constants it defines as errors or Failed (see Core.Command), so that later commands using them fail silently.  However, quitting stops everything. *)
      let is_quit (d : Reporter.Code.t Asai.Diagnostic.t) =
        match d.message with
        | Quit _ -> true
        | _ -> false in
      (* The errors and other diagnostics of the command are passed on immediately, so that they are interleaved correctly with the output of commands like "echo".  If there were any errors, failing_on_errors raises a fatal error at the end, which we turn into a mortal one and record.  But if the "option" command fails, nothing else in the source can be checked, so we stop. *)
      Reporter.mortalize
        ~fallback:(fun () -> failed := true)
        ~passthrough:(fun d -> is_quit d || Parser.Command.is_option cmd)
        (fun () ->
          (* We discard the offset and hole information, since this is not used in interactive mode. *)
          ignore (Reporter.failing_on_errors ~why:"command" (fun () -> execute_command cmd)));
      let ws =
        match renderer with
        | Some render ->
            let ws =
              if cdns = `Bof || (cdns <> `None && cdns = new_cdns) then
                Whitespace.normalize_no_blanks ws
              else Whitespace.normalize 2 ws in
            let space_before_starting_comment = if cdns = `Bof then Some 0 else None in
            let pcmd, wcmd = Parser.Command.pp_command cmd in
            render
              (pp_ws ?space_before_starting_comment (if cdns = `Bof then `None else `Cut) ws ^^ pcmd);
            wcmd
        | None -> [] in
      let p, src = restart p src in
      batch ~block renderer failed p src new_cdns ws

(* Wrapper around Parser.Command.execute that passes it the correct callbacks.  Does NOT check flags or reformat.  An uncaught "Failure" from anywhere inside a command (e.g. an internal invariant checked with "failwith") is a bug, so we convert it here into an ordinary fatal Anomaly.  This way it is reported like any other bug, and the caller -- an interactive loop, or the loading of another input file -- can carry on afterwards, rather than the exception escaping all the way out to the handler in Top.run_top and killing the whole session. *)
and execute_command cmd =
  let action_taken () = Loading.modify (fun s -> { s with actions = true }) in
  let get_file file = load_file file false in
  (* Any command that depends on the type theory ends the source's option block and fixes the type theory.  Normally the parser has already done that, before parsing the command (see before_theory). *)
  if (not (Parser.Command.precedes_theory cmd)) && Versioned.get Options.state = `Open then
    end_option_block None;
  let before = Origin.current () in
  let execute () =
    try Parser.Command.execute ~action_taken ~get_file ~declare_option cmd
    with Failure str -> fatal (Anomaly ("failure: " ^ str)) in
  let result =
    match before with
    (* An interactive command that fails is undone, so we also forget any files it loaded.  Otherwise, if an "import" failed because of errors in the file, repeating it would find the file already loaded and silently succeed, whereas it should load the file again, reporting any errors that the user hasn't fixed in the meantime.  In a file or string, by contrast, we go on after a failed import with whatever names it did define, so a file with errors stays loaded, and its errors are reported only once however many times it's imported. *)
    | Instant _ -> Loaded.forgetting_on_failure execute
    | Top | File _ -> execute () in
  (* A query that succeeds at the instant where a command closed the option block marks it as closed by a query, since ProofGeneral won't tell us if the query is retracted (see Options.state).  We recognize a query by its staying at the same instant. *)
  (match Origin.current () with
  | Instant _ as now
    when now = before
         && (not (Parser.Command.precedes_theory cmd))
         && Versioned.get Options.state = `Closed `Command ->
      Versioned.set Options.state (`Closed `Query)
  | _ -> ());
  result
