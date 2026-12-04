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
    (* The type theory options specified by command-line flags.  Unlike a source file, the command line specifies only a *partial* set of options: it constrains the ones it mentions and says nothing about the rest.  So when a file is loaded, these can only agree with the file or conflict with it; they determine the type theory only when there is no file, as with -e, stdin, or interactive mode. *)
    cmdline : Options.partial;
    (* Fix the type theory to the given options.  This is a callback because installing higher observational type theory means loading its bootstrap, which lives in a library that depends on this one. *)
    install : Options.t -> unit;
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

  open Effect.Deep

  let run f =
    (* All the files that have been loaded so far in this run of the program, along with their export namespaces, file identifiers, files that *they* import transitively, digest of the source that was loaded, and whether they were explicitly invoked on the command line. *)
    let loaded_files : (FilePath.filename, data * Digest.t option) Hashtbl.t = Hashtbl.create 20 in
    (* The complete merged namespace of all the files explicitly given on the command line so far.  Imported into -e and -i.  We compute it lazily because if there is no -e or -i we don't need it.  (And also so that we won't try to read the flags before they're set.)  It starts as the "current" namespace, which should be the top-level one. *)
    let loaded_contents : Scope.trie Lazy.t ref = ref (Lazy.from_val (Scope.get_visible ())) in
    try f () with
    | effect Add_to_files (file, data, digest), k ->
        Hashtbl.add loaded_files file (data, digest);
        continue k ()
    | effect Get_file file, k -> continue k (Hashtbl.find_opt loaded_files file)
    | effect Add_to_scope trie, k ->
        let old = !loaded_contents in
        loaded_contents := lazy (Scope.Mod.union ~prefix:Emp (Lazy.force old) trie);
        continue k ()
    (* Add something to the complete merged namespace. *)
    | effect Get_scope, k -> continue k (Lazy.force !loaded_contents)

  let add_to_scope trie = Effect.perform (Add_to_scope trie)
  let get_scope () = Effect.perform Get_scope
  let get_file file = Effect.perform (Get_file file)

  let add_to_files filename trie globals file old_imports explicit digest =
    Effect.perform (Add_to_files (filename, { trie; globals; file; old_imports; explicit }, digest))
end

(* What the current source has said so far about the type theory.  This is versioned so that in interactive mode it can be undone.  Installing the type theory in interactive mode resets it (see Origin.at_top), but that's harmless, since once the type theory is installed the options declared are only compared to that. *)
module Declared = struct
  type t = {
    (* The options declared so far by the leading "option" commands. *)
    options : Options.partial;
    (* Whether a command that depends on the type theory has been executed, after which a further "option" command is an error. *)
    started : bool;
  }

  let empty = { options = Options.empty; started = false }
  let state : t Versioned.t = Versioned.make ~default:(fun () -> empty) ~inherit_values:true
end

(* Add the declarations of one "option" command to those of the current source.  We record them even if the type theory has already been fixed, since a file has to agree with the options in force on everything, including what it doesn't declare: see fix_source_options. *)
let declare_option opts =
  let source = (Loading.get ()).source in
  let declared = Versioned.get Declared.state in
  if declared.started then fatal Option_not_at_start;
  match Options.merge opts declared.options with
  | Error ds ->
      (* We keep the earlier value of each field they disagree about, so that the error is blamed on this command, but we still take the fields this command adds: dropping it entirely could leave a set of options that fails validation, and that error would distract from the conflict that caused it. *)
      Versioned.set Declared.state { declared with options = Options.union opts declared.options };
      fatal (Conflicting_options (source, "an earlier 'option' command in it", ds))
  | Ok options -> (
      Versioned.set Declared.state { declared with options };
      (* If the options have already been fixed, by an earlier source or the command line, this declaration must agree with them.  In a file or string, that is checked at the end of its option block, which abandons the whole source if they don't agree, since nothing in it can be checked under the theory in force.  But interactive input has no end of the option block to wait for, so there we check each declaration as it comes. *)
      match (Options.installed (), Origin.current ()) with
      | Some current, Instant _ -> (
          match Options.agree current opts with
          | Ok () -> ()
          | Error ds -> fatal (Conflicting_options (source, "the options already in force", ds)))
      | _ -> ())

(* Fix the type theory options, if they haven't been fixed already, or check that they agree with those in force if they have.  This happens at the end of the option block of a source -- its leading "option" commands -- just before the first command that depends on the type theory is parsed, or at the end of the source if there is no such command.

   A *file* specifies a total set of options: the absence of an "option parametric" command asserts higher observational type theory just as positively as its presence asserts parametricity, and the absence of an "option modal" command asserts the trivial mode theory.  So if a file is the first source to fix the options, its completed set becomes the options in force, and the command-line flags, which are only partial, must agree with it.  If the options have already been fixed, the file's completed set must agree with them exactly.

   A string executed with -e, or input entered interactively or in ProofGeneral, is not a complete artifact in the same way, so it specifies only a partial set: it is merged with the command-line flags rather than checked against them. *)
let fix_source_options ~(source : string) ~(total : bool) (declared : Options.partial) =
  let flags = Flags.read () in
  let conflict other ds = fatal (Conflicting_options (source, other, ds)) in
  match Options.installed () with
  | None ->
      let opts =
        if total then (
          let opts = Options.complete declared in
          (match Options.agree opts flags.cmdline with
          | Ok () -> ()
          | Error ds -> conflict "the command line" ds);
          opts)
        else
          match Options.merge flags.cmdline declared with
          | Ok p -> Options.complete p
          | Error ds -> conflict "the command line" ds in
      (match Options.validate opts with
      | Ok () -> ()
      | Error msgs -> fatal (Invalid_options msgs));
      (* We are no longer at the toplevel, but the type theory has to be visible in files that are imported later, and in interactive mode to survive an undo.  Installing it at the toplevel discards what the current source has declared (see Origin.at_top), but we restore that, since the end of the option block is checked again if the first command after it fails. *)
      let declared = Versioned.get Declared.state in
      Origin.at_top (fun () -> flags.install opts);
      Versioned.set Declared.state declared
  | Some current -> (
      (* The options are already in force, so all we can do is check that this source agrees with them.  A file has to agree on everything, since its silence is an assertion; other sources only on what they mention. *)
      let declared = if total then Options.to_partial (Options.complete declared) else declared in
      match Options.agree current declared with
      | Ok () -> ()
      | Error ds -> conflict "the options already in force" ds)

(* How a source treats its option block.  A file specifies a total set of options, a string a partial one (see fix_source_options), and both end their option block at the end of the source if not before.  Interactive and ProofGeneral input arrives one interaction at a time, each a separate source: an interaction consisting of "option" commands is an option block of its own and ends it (see execute_interactive), while any other interaction ends it at its first command that depends on the type theory. *)
type block = [ `File | `String | `Interactive ]

(* End the option block of the current source: fix the type theory from what it has declared, or check that it agrees with the theory already in force. *)
let end_option_block (block : block) =
  fix_source_options ~source:(Loading.get ()).source ~total:(block = `File)
    (Versioned.get Declared.state).options

(* What to do before parsing the next command of a source, while its option block may still be open (see Parser.Command.Parse.restart_parse).  The block is open until a command that depends on the type theory has been executed.  Until then we look ahead before parsing each command, and if it depends on the type theory we end the block, so that the command can be parsed with the notations for the universes, which are named after the modes of the mode theory. *)
let before_theory (block : block) =
  if (Versioned.get Declared.state).started then None else Some (fun () -> end_option_block block)

(* Fix the type theory, if it hasn't been fixed already, from what the current source has declared so far.  This is for when there is no input at all, and as a fallback for commands that are executed without having been parsed by a parser that ends the option block. *)
let fix_options () =
  if Options.installed () = None then
    fix_source_options ~source:(Loading.get ()).source ~total:false
      (Versioned.get Declared.state).options

(* Parse the input of one interaction in interactive or ProofGeneral mode, fixing the type theory first if it is a command that depends on it. *)
let parse_interactive (content : string) =
  Parser.Command.parse_interactive ?before_theory:(before_theory `Interactive) content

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
           Options.marshal chan (Options.get ());
           Marshal.to_channel chan digest [];
           Marshal.to_channel chan file [];
           Marshal.to_channel chan imports [];
           Marshal.to_channel chan import_digests [];
           Global.to_channel_origin chan (File file) [];
           Parser.Scope.to_channel chan trie [];
           Marshal.to_channel chan (Loading.get ()).actions [];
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
          if options <> Options.get () || source_digest filename <> Some digest then None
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
  Loading.modify (fun s -> { s with source = Printf.sprintf "the string '%s'" title });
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

(* Parse, execute (if requested by Flags), and reformat (if requested by Flags) all the commands in a source.  If a command fails, we report its errors and go on to the next one, recording that something failed.  The block argument says how the source treats its option block (see before_theory). *)
and batch ~(block : block) renderer failed p src cdns ws =
  let restart p src =
    Parser.Command.Parse.restart_parse ?before_theory:(before_theory block) p src in
  match Parser.Command.Parse.final p with
  | Eof -> (
      (* A file or string with nothing after its option block ends it at its end. *)
      if block <> `Interactive && not (Versioned.get Declared.state).started then
        end_option_block block;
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
      (* The errors and other diagnostics of the command are passed on immediately, so that they are interleaved correctly with the output of commands like "echo".  If there were any errors, failing_on_errors raises a fatal error at the end, which we turn into a mortal one and record. *)
      Reporter.mortalize
        ~fallback:(fun () -> failed := true)
        ~passthrough:is_quit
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

(* Execute the commands of one interaction in interactive or ProofGeneral mode, as parsed by parse_interactive.  A sequence of "option" commands, such as the option block that ProofGeneral sends at the beginning of a buffer, also ends the option block, fixing the type theory, so that it can't be changed after this without restarting Narya.  If any of them fails, none of them has any effect. *)
and execute_interactive (cmds : Parser.Command.t list) =
  match cmds with
  | [] -> (None, [])
  | [ cmd ] when not (Parser.Command.is_option cmd) -> execute_command cmd
  | _ ->
      let declared = Versioned.get Declared.state in
      (try
         List.iter (fun cmd -> ignore (execute_command cmd)) cmds;
         end_option_block `Interactive
       with e ->
         Versioned.set Declared.state declared;
         raise e);
      (None, [])

(* Print the commands of one interaction, with the whitespace and comments before, between, and after them, as the reformatter prints them in a file. *)
and pp_interactive prews (cmds : Parser.Command.t list) =
  let rec go doc = function
    | [] -> doc
    | [ cmd ] ->
        let pcmd, wcmd = Parser.Command.pp_command cmd in
        doc ^^ pcmd ^^ pp_ws `None wcmd
    | cmd :: cmds ->
        let pcmd, wcmd = Parser.Command.pp_command cmd in
        go (doc ^^ pcmd ^^ pp_ws `Cut (Whitespace.normalize_no_blanks wcmd)) cmds in
  go (pp_ws `None prews) cmds

(* Wrapper around Parser.Command.execute that passes it the correct callbacks.  Does NOT check flags or reformat.  An uncaught "Failure" from anywhere inside a command (e.g. an internal invariant checked with "failwith") is a bug, so we convert it here into an ordinary fatal Anomaly.  This way it is reported like any other bug, and the caller -- an interactive loop, or the loading of another input file -- can carry on afterwards, rather than the exception escaping all the way out to the handler in Top.run_top and killing the whole session. *)
and execute_command cmd =
  let action_taken () = Loading.modify (fun s -> { s with actions = true }) in
  let get_file file = load_file file false in
  (* Any command that depends on the type theory ends the source's option block and fixes the type theory.  Normally the parser has already done that, before parsing the command (see before_theory). *)
  let precedes_theory = Parser.Command.precedes_theory cmd in
  if not precedes_theory then fix_options ();
  let result =
    try Parser.Command.execute ~action_taken ~get_file ~declare_option cmd
    with Failure str -> fatal (Anomaly ("failure: " ^ str)) in
  (* We record this only now, so that in interactive mode it belongs to the new instant created by the command, and is undone along with it. *)
  if not precedes_theory then Versioned.modify Declared.state (fun s -> { s with started = true });
  result
