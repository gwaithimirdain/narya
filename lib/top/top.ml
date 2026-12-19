(* This file contains all the code for the main executable that doesn't specify how we interact with the user (such as parsing command-line arguments and running an interactive REPL).  Thus, it can be shared between the ordinary executable and any variants like the in-browser javascript version. *)

open Bwd
open Util
open Core
open Origin
open Reporter
open Readback
open Parser
module Execute = Execute

(* Global flags, as set for instance by command-line arguments. *)
let inputs : [ `String of string | `File of string | `Stdin ] Bwd.t ref = ref Emp
let anon_arg filename = inputs := Snoc (!inputs, `File filename)
let verbose = ref false
let reformat = ref true
let unicode = ref true

(* The type theory options specified by command-line flags, if any were given. *)
let cmdline_options : Options.t option ref = ref None
let hott_deprecated = ref false

(* Which type theory flags were given on the command line, in the order they were written.  Setting the type theory from the command line is deprecated in favor of "option" commands in the source, which is where the type theory belongs: it is a property of the code, not of an invocation.  A run with no source file at all can still set it, either with -e "option ..." or, in interactive and ProofGeneral mode, by entering the "option" command before anything else. *)
let deprecated_flags : string Bwd.t ref = ref Emp

let note_deprecated_flag f =
  if not (Bwd.exists (fun x -> x = f) !deprecated_flags) then
    deprecated_flags := Snoc (!deprecated_flags, f)

let source_only = ref false
let no_write_compiled = ref false
let number_metas = ref true
let parenthesize_arguments = ref false
let extra_spaces = ref true
let show_implicits = ref false
let display_size = ref Display.default.size
let show_unique_keys = ref false
let show_notations = ref true
let show_modes = ref false
let variables = ref None

(* Helpers for the command-line flags that set individual type theory options. *)
let set_option f =
  cmdline_options := Some (f (Option.value ~default:Options.defaults !cmdline_options))

let set_theory name = set_option (fun o -> { o with theory = name })

let set_names f str =
  let xs = List.filter (fun x -> x <> "") (String.split_on_char ',' str) in
  set_option (fun o -> f o xs)

(* The deprecated command-line flags -parametric, -arity, -direction, -internal, and -external together specify one direction of parametricity, which is added to the options once all the flags have been read (see [cmdline_direction]). *)
let parametric_flag = ref false
let arity_flag : int option ref = ref None
let direction_flag : (char * string list) option ref = ref None
let internal_flag : bool option ref = ref None
let set_parametric () = parametric_flag := true
let set_arity n = arity_flag := Some n
let set_internal b = internal_flag := Some b

(* Given a string like "r,refl,Id" as in a command-line "-direction" argument, set the direction character and the reflexivity names. *)
let set_refls str =
  match String.split_on_char ',' str with
  | [] -> raise (Failure "Empty direction names")
  | c :: _ when String.length c <> 1 || c.[0] < 'a' || c.[0] > 'z' ->
      raise (Failure "Direction name must be a single lowercase letter")
  | c :: names -> direction_flag := Some (c.[0], names)

(* Add the direction specified by those flags, if any, to the command-line options. *)
let cmdline_direction () =
  (* Without -parametric, the flags can only describe the direction of higher observational type theory, as they did when it was the default. *)
  let flags =
    List.filter_map
      (fun (flag, ok) -> if ok then None else Some flag)
      [
        ("-arity", Option.fold ~none:true ~some:(fun n -> n = 2) !arity_flag);
        ( "-direction",
          Option.fold ~none:true
            ~some:(fun (c, names) -> c = Options.hott_letter && names = Options.hott_names)
            !direction_flag );
        ("-external", Option.value ~default:true !internal_flag);
      ] in
  match (!parametric_flag, !direction_flag) with
  | false, _ -> if flags <> [] then fatal (Flags_require_parametric flags)
  | true, None -> fatal (Flags_require_parametric [])
  | true, Some (letter, names) ->
      set_option (fun o ->
          Options.add_direction o
            {
              letter;
              names;
              arity = Option.value ~default:2 !arity_flag;
              internal = Option.value ~default:true !internal_flag;
            })

(* This exception is raised when a fatal error occurs in loading the non-interactive inputs.  The caller should catch it and perform an appropriate kind of "exit".  *)
exception Exit

(* Enter the type theory in force in the current source, at the end of its option block, with the names that it gives to the generators of the mode theory: record those names, and add the universe notations (named after the modes) and the names of the bootstrap to its scope.  This happens in every source, whether or not it was the one that installed the type theory. *)
let enter_theory names =
  Scope.set_gennames names;
  Parser.Builtins.enter_universes ();
  Scope.include_theory_names ()

(* This function is called to wrap whatever "interactive mode" is implemented by the caller.  It sets up the environment and all the effect handlers based on the global flags, loads all the files and strings specified in the global flags, and then runs the callback. *)
let run_top ?use_ansi ?onechar_ops ?digit_vars ?ascii_symbols ?(interactive = true)
    ?(install_hott = fun () -> Yuujinchou.Trie.empty) f =
  Check.Oracle.run ~ask:(fun _ -> Ok ()) @@ fun () ->
  Lexer.Specials.run ?onechar_ops ?ascii_symbols ?digit_vars @@ fun () ->
  Parser.Unparse.install ();
  Origin.run @@ fun () ->
  (* Only the builtins that don't depend on the mode theory can be installed now; the universe notations wait until the options are fixed. *)
  Parser.Builtins.install ();
  Parser.Scope.Mod.run @@ fun () ->
  Unparse.MetaDefs.run_empty @@ fun () ->
  Display.run
    ~init:
      {
        chars = (if !unicode then `Unicode else `ASCII);
        metas = (if !number_metas then `Numbered else `Anonymous);
        argstyle = (if !parenthesize_arguments then `Parens else `Spaces);
        spacing = (if !extra_spaces then `Wide else `Narrow);
        implicits = (if !show_implicits then `Show else `Hide);
        unique_keys = (if !show_unique_keys then `Show else `Hide);
        notations = (if !show_notations then `Show else `Hide);
        modes = (if !show_modes then `Show else `Hide);
        degeneracy_names = Display.default.degeneracy_names;
        lets = Display.default.lets;
        size = !display_size;
        holes = `Without_number;
        variables =
          (match !variables with
          | Some xs -> String.split_on_char ',' xs
          | None -> Display.default.variables);
      }
  @@ fun () ->
  Annotate.run @@ fun () ->
  Readback.Displaying.run ~env:false @@ fun () ->
  Core.Positivity.run @@ fun () ->
  Core.Meta.run_owner @@ fun () ->
  (* A temporary Reporter.run to report these errors *)
  ( Reporter.run
      ~emit:(fun d ->
        if !verbose || d.severity = Error || d.severity = Warning then
          Reporter.display ?use_ansi ~output:stderr d)
      ~mortal:(Reporter.display ?use_ansi ~output:stderr)
      ~fatal:(fun _ d ->
        Reporter.display ?use_ansi ~output:stderr d;
        raise Exit)
  @@ fun () ->
    if !hott_deprecated then Reporter.emit (Deprecated "-hott (this is now the default)");
    (match !deprecated_flags with
    | Emp -> ()
    | flags ->
        Reporter.emit
          (Deprecated
             (Printf.sprintf "type theory command line flags (%s); use 'option' commands"
                (String.concat " " (Bwd.to_list flags)))));
    cmdline_direction ();
    cmdline_options := Option.map Options.complete !cmdline_options;
    (* The argument of -variables must be a nonempty comma-separated list of valid variable names. *)
    match !variables with
    | Some str ->
        List.iter
          (fun x ->
            Reporter.try_with ~fatal:(fun _ -> fatal (Invalid_variable [ x ])) @@ fun () ->
            match Lexer.single x with
            (* We require y = x so that names with surrounding whitespace, which the lexer would skip over, are also rejected, since the raw string is what gets stored in the Display state. *)
            | Some (Ident [ y ]) when y = x && Lexer.valid_var y -> ()
            | _ -> Reporter.fatal (Invalid_variable [ x ]))
          (String.split_on_char ',' str)
    | None -> () );
  (* The type theory itself isn't installed here: it isn't known until the "option" command of the first source, if any, has been read.  See [install_options] below and Execute.fix_options. *)
  Reporter.run
    ~emit:(fun d ->
      if !verbose || d.severity = Error || d.severity = Warning then
        Reporter.display ?use_ansi ~output:stderr d)
    ~mortal:(Reporter.display ?use_ansi ~output:stderr)
    ~fatal:(fun _ d ->
      Reporter.display ?use_ansi ~output:stderr d;
      raise Exit)
  @@ fun () ->
  (* Some anomalies are thrown as Failure instead because they're in code that's defined before Reporter. *)
  try
    (* Printing errors that happen outside of any other error should be reported as fatal errors on their own. *)
    Reporter.Code.PrintingError.run ~env:(fun d -> fatal d) @@ fun () ->
    let top_files =
      Bwd.fold_right
        (fun input acc ->
          match input with
          | `File file -> Execute.normalize_filename (Sys.getcwd ()) file :: acc
          | _ -> acc)
        !inputs [] in
    Subtype.run @@ fun () ->
    Execute.Flags.run
      ~env:
        {
          cmdline = !cmdline_options;
          install_hott;
          enter = enter_theory;
          source_only = !source_only;
          no_write_compiled = !no_write_compiled;
          top_files;
          reformat = !reformat;
        }
    @@ fun () ->
    Execute.Loaded.run @@ fun () ->
    Execute.Loading.run
      ~init:
        {
          cwd = Sys.getcwd ();
          parents = Emp;
          imports = Emp;
          imported = Execute.Filenames.empty;
          actions = false;
          source = "the command line";
          file_role = None;
          inherited_options = false;
        }
    @@ fun () ->
    Mbwd.miter
      (fun [ input ] ->
        let source =
          match input with
          | `File filename ->
              let _ = Execute.load_file filename true in
              `File filename
          | `Stdin ->
              let content = In_channel.input_all stdin in
              let _ = Execute.load_string "stdin" content in
              `Stdin
          (* Command-line strings have all the previous units loaded without needing to import them. *)
          | `String content ->
              let _ =
                Execute.load_string ~init_visible:(Execute.Loaded.get_scope ())
                  "command-line exec string" content in
              `String in
        (* Within an input, we go on after a failing command, but if an input had any errors we stop, since later inputs may depend on it. *)
        if Reporter.moribund () then Reporter.fatal (Fatalize "input");
        if Global.unsolved_holes () > 0 then Reporter.fatal (Open_holes_remaining source))
      [ !inputs ];
    (* If no input has fixed the type theory yet and we aren't about to enter an interactive loop -- during the higher observational bootstrap, say -- then the command-line flags determine it, and this is where they are validated.  When we *are* entering an interactive loop we leave the options open, so that an "option" block at the top of the buffer being processed can still fix them; see Execute.before_theory. *)
    if not interactive then Execute.fix_options ();
    (* Interactive mode also has all the other units loaded.  Note that this should affect the "Top" origin. *)
    Scope.set_visible (Execute.Loaded.get_scope ());
    if interactive then (
      Origin.set_interactive ();
      (* For messages about the "option" command of interactive input. *)
      Execute.Loading.modify (fun s -> { s with source = "interactive input" }));
    f ()
  with Failure str -> fatal (Anomaly ("failure: " ^ str))

(* Some applications may not be able to put their entire main loop inside a single call to "run_top".  Specifically, js_of_ocaml applications may need to return control to the browser periodically, but want to maintain the state that's normally stored in the effect handlers wrapped by run_top.  To accommodate this, we implement a "pausable" coroutine version of run_top, using effects, that saves a continuation inside all the handlers and returns to it whenever needed.  When our run_top callback finishes a single command, it yields control by performing the "Yield" effect, passing the output of the command it just executed.  The handler for this effect doesn't immediately continue, but stores the continuation in a global variable and returns control to the caller.  Then when we need to re-enter run_top, the continuation is resumed, passing it the code to be executed. *)

module Pauseable (R : Signatures.Type) = struct
  open Effect.Deep

  type _ Effect.t += Yield : R.t -> (unit -> R.t) Effect.t

  exception Halt

  (* The stored continuation, which points into the callback inside run_top. *)
  let cont : (unit -> R.t, R.t) continuation option ref = ref None

  (* The coroutine.  This calls itself with an infinite recursion and so never actually returns in an ordinary way, only by performing effects.  But it is declared to have a return type of R.t, to match that of the effects. *)
  let rec corun_top (f : unit -> R.t) : R.t =
    (* The "Yield" effect returns control to the caller until we are continued.  At that point execution resumes here with a new callback, which we then pass off to ourselves recursively. *)
    corun_top (Effect.perform (Yield (f ())))

  (* Whenever we need to restart, we discontinue the continuation, if any, and reset it. *)
  let halt () =
    try
      match !cont with
      | Some k ->
          let _ = discontinue k Halt in
          ()
      | None -> ()
    with Halt -> cont := None

  (* We initialize the setup by calling run_top inside the effect handler. *)
  let init ?use_ansi ?onechar_ops ?digit_vars ?ascii_symbols ?install_hott f =
    (* First we discontinue any existing continuation, to avoid leaks. *)
    halt ();
    try
      run_top ?use_ansi ?onechar_ops ?digit_vars ?ascii_symbols ?install_hott @@ fun () ->
      corun_top f
    with effect Yield output, k ->
      cont := Some k;
      output

  (* After startup, the caller calls "next" with a callback to be executed inside the run_top handlers and return a value. *)
  let next (f : unit -> R.t) : R.t =
    continue (!cont <|> Anomaly "missing continuation in Pauseable.next") f
end
