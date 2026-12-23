(* This file implements the main executable, with parsing command-line flags and the ordinary and proofgeneral interactive modes. *)

open Bwd
open Util
open Core
open Origin
open Parser
open React
open Lwt
open LTerm_text
open Print
open PPrint
open Top

let usage_msg = "narya [options] <file1> [<file2> ...]"
let interactive = ref false
let proofgeneral = ref false
let show_version = ref false
let mode_theories = ref 0
let old_discreteness = ref false

(* Undocumented flag used for testing: interpret a given file or command-line string as if it were entered in interactive mode. *)
let fake_interacts : string Bwd.t ref = ref Emp

(* Undocumented flag used for testing: always display ANSI colors even if the terminal doesn't support them. *)
let use_ansi = ref false

(* The mode theory selection flags, generated from the registry in Modal.Theories.  That registry records each theory's compatibility requirements (whether it needs parametricity, whether it permits externality, whether it restricts the arity) as data, so that they can all be checked at once by Options.validate. *)
let theory_flags =
  List.concat_map
    (fun (e : Modal.Theories.entry) ->
      if e.name = Modal.Theories.trivial then []
      else
        let set () =
          note_deprecated_flag ("-" ^ e.flag);
          set_theory e.name;
          mode_theories := !mode_theories + 1 in
        (* A theory with no description is hidden from the usage message. *)
        ( "-" ^ e.flag,
          Arg.Unit set,
          if e.doc = "" then "" else "Select " ^ String.uncapitalize_ascii e.doc )
        :: List.map
             (fun alias -> ("-" ^ String.concat "-" alias, Arg.Unit set, "alias of -" ^ e.flag))
             e.aliases)
    Modal.Theories.all

let speclist =
  [
    ("-version", Arg.Set show_version, "Show version and exit");
    ("-interactive", Arg.Set interactive, "Enter interactive mode (also -i)");
    ("-i", Arg.Set interactive, "");
    ("-proofgeneral", Arg.Set proofgeneral, "Enter proof general interaction mode");
    ( "-exec",
      Arg.String (fun str -> inputs := Snoc (!inputs, `String str)),
      "Execute a string, after all files loaded (also -e)" );
    ("-e", Arg.String (fun str -> inputs := Snoc (!inputs, `String str)), "");
    ("-verbose", Arg.Set verbose, "Show verbose messages (also -v)");
    ("-v", Arg.Set verbose, "");
    ( "-no-reformat",
      Arg.Clear reformat,
      "Don't automatically reformat files supplied on the command line" );
    ("-unicode", Arg.Set unicode, "Display and reformat code using Unicode for built-ins (default)");
    ("-ascii", Arg.Clear unicode, "Display and reformat code using ASCII for built-ins");
    ("-hide-implicits", Arg.Clear show_implicits, "Hide implicit arguments (default)");
    ("-show-implicits", Arg.Set show_implicits, "Display implicit arguments");
    ( "-display-size",
      Arg.String
        (fun n ->
          display_size :=
            match n with
            | "∞" | "infinity" -> None
            | _ -> (
                match int_of_string_opt n with
                | Some n when n > 0 -> Some n
                | _ -> raise (Arg.Bad ("invalid display size: " ^ n)))),
      "Truncate displayed terms with more than this many subterms (default 2000), or ∞ for no limit"
    );
    ( "-hide-unique-keys",
      Arg.Clear show_unique_keys,
      "Hide keys that are the unique one between their endpoints (default)" );
    ( "-show-unique-keys",
      Arg.Set show_unique_keys,
      "Display keys that are the unique one between their endpoints" );
    ( "-show-notations",
      Arg.Set show_notations,
      "Display constants and constructors using their notations (default)" );
    ( "-hide-notations",
      Arg.Clear show_notations,
      "Display constants and constructors by name, ignoring their notations" );
    ( "-hide-modes",
      Arg.Clear show_modes,
      "Don't display the modes of echoed terms and holes (default)" );
    ("-show-modes", Arg.Set show_modes, "Display the modes of echoed terms and holes");
    ("-variables", Arg.String (fun str -> variables := Some str), "Default variable names");
    ( "-arity",
      Arg.Int
        (fun n ->
          note_deprecated_flag "-arity";
          set_arity n),
      "Arity of the direction of parametricity added by -parametric (default = 2)" );
    ( "-direction",
      Arg.String
        (fun str ->
          note_deprecated_flag "-direction";
          set_refls str),
      "Letter and reflexivity names of the direction of parametricity added by -parametric" );
    ( "-internal",
      Arg.Unit
        (fun () ->
          note_deprecated_flag "-internal";
          set_internal true),
      "Set parametricity to internal (default)" );
    ( "-external",
      Arg.Unit
        (fun () ->
          note_deprecated_flag "-external";
          set_internal false),
      "Set parametricity to external" );
    ( "-parametric",
      Arg.Unit
        (fun () ->
          note_deprecated_flag "-parametric";
          set_parametric ()),
      "Add a direction of parametricity, named by -direction" );
    ("-hott", Arg.Set hott_deprecated, "");
    ("-deprecated-discreteness", Arg.Set old_discreteness, "");
    ("-discreteness", Arg.Set old_discreteness, "");
    ("-source-only", Arg.Set source_only, "Load all files from source (ignore compiled versions)");
    ( "-no-write-compiled",
      Arg.Set no_write_compiled,
      "Don't write compiled versions of files (but still load existing ones)" );
    ( "-dtt",
      Arg.Unit
        (fun () ->
          note_deprecated_flag "-dtt";
          set_parametric ();
          set_arity 1;
          set_refls "d";
          set_internal false;
          set_theory [ "discrete"; "tconn" ];
          mode_theories := !mode_theories + 1),
      "Abbreviation for -parametric -arity 1 -direction d -external -discrete-tconn" );
    ( "-modes",
      Arg.String
        (fun str ->
          note_deprecated_flag "-modes";
          set_names (fun o xs -> { o with modes = xs }) str),
      "set the names of modes" );
    ( "-modalities",
      Arg.String
        (fun str ->
          note_deprecated_flag "-modalities";
          set_names (fun o xs -> { o with modalities = xs }) str),
      "set the names of modalities" );
    ( "-modalcells",
      Arg.String
        (fun str ->
          note_deprecated_flag "-modalcells";
          set_names (fun o xs -> { o with modalcells = xs }) str),
      "set the names of modal cells" );
    ("--help", Arg.Unit (fun () -> ()), "");
    ("-", Arg.Unit (fun () -> inputs := Snoc (!inputs, `Stdin)), "");
    ("-fake-interact", Arg.String (fun str -> fake_interacts := Snoc (!fake_interacts, str)), "");
    ("-number-metas", Arg.Set number_metas, "");
    ("-anonymous-metas", Arg.Clear number_metas, "");
    ("-parenthesize-arguments", Arg.Set parenthesize_arguments, "");
    ("-juxtapose-arguments", Arg.Clear parenthesize_arguments, "");
    ("-remove-spaces", Arg.Clear extra_spaces, "");
    ("-use-ansi", Arg.Set use_ansi, "");
  ]
  @ theory_flags

(* Act as a child process bootstrapping a type theory, if we are one (see Hott.generate). *)
let () = Hott.child ()

(* Parse the command-line arguments and ensure that we have something to do. *)
let () =
  Arg.parse speclist anon_arg usage_msg;
  if !show_version then (
    print_endline (String.trim [%blob "version.txt"]);
    exit 0);
  if !old_discreteness then (
    Printf.eprintf "-discreteness has been removed; use discrete modalities instead.";
    exit 1);
  if !mode_theories > 1 then (
    Printf.fprintf stderr "too many mode theories! specify only one.";
    exit 1);
  (* The remaining compatibility checks between the type theory flags are performed by Options.validate, once the complete set of options is known.  If any are given, the flags specify a complete set of options, the rest taking their default values, which any source that specifies the options must agree with exactly. *)
  if
    Bwd.is_empty !inputs
    && (not !interactive)
    && (not !proofgeneral)
    && Bwd.is_empty !fake_interacts
  then (
    Printf.fprintf stderr "No input files specified\n";
    Arg.usage speclist usage_msg;
    exit 1)

let ( let* ) f o = Lwt.bind f o

class read_line terminal history prompt =
  object (self)
    inherit LTerm_read_line.read_line ~history ()
    inherit [Zed_string.t] LTerm_read_line.term terminal
    method! show_box = false
    initializer self#set_prompt (S.const (eval [ B_underline true; S prompt; B_underline false ]))
  end

(* Run the Read-Eval-Print Loop for interactive mode using Zed, Lwt, and Readline. *)
let rec repl terminal history buf =
  let buf, prompt =
    match buf with
    | Some buf -> (buf, "")
    | None -> (Buffer.create 70, "narya\n") in
  (* Read lines and accumulate their contents until we find a blank line, indicating that the command is over. *)
  let* command =
    Lwt.catch
      (fun () ->
        let rl = new read_line terminal (LTerm_history.contents history) prompt in
        rl#run >|= fun command -> Some command)
      (function
        | Sys.Break -> return None
        | exn -> Lwt.fail exn) in
  match command with
  | Some command ->
      let str = Zed_string.to_utf8 command in
      if str = "" then (
        let str = Buffer.contents buf in
        let* () = Lwt_io.flush Lwt_io.stdout in
        let use_ansi = if !use_ansi then Some true else None in
        (* In interactive mode, we display all messages verbosely, and don't quit on fatal errors except for the Quit command. *)
        ( Reporter.run ~emit:(Reporter.display ?use_ansi ~output:stdout)
            ~mortal:(Reporter.display ?use_ansi ~output:stdout) ~fatal:(fun errs d ->
              let d = Reporter.not_all_silent "interactive command" errs d in
              Reporter.display ?use_ansi ~output:stdout d;
              match d.message with
              | Quit _ -> exit 0
              | _ -> ())
        @@ fun () ->
          (* This fixes the type theory before parsing the command, if it depends on it. *)
          match Execute.parse_interactive str with
          | _, Some { value = cmd; _ } ->
              (* We ignore the hole data, which is only for ProofGeneral. *)
              let _ = Execute.execute_command cmd in
              Global.notify_holes ()
          | _ -> () );
        LTerm_history.add history (Zed_string.of_utf8 (String.trim str));
        repl terminal history None)
      else (
        Buffer.add_string buf str;
        Buffer.add_char buf '\n';
        repl terminal history (Some buf))
  | None -> repl terminal history None

let history_file = Unix.getenv "HOME" ^ "/.narya_history"

(* Initialize LTerm and Lwt for the interactive mode REPL. *)
let interact () =
  let* () = LTerm_inputrc.load () in
  let history = LTerm_history.create [] in
  let* () = LTerm_history.load history history_file in
  Lwt.catch
    (fun () ->
      let* terminal = Lazy.force LTerm.stdout in
      repl terminal history None)
    (function
      | LTerm_read_line.Interrupt ->
          let* () = LTerm_history.save history history_file in
          Lwt.return ()
      | exn ->
          let* () = LTerm_history.save history history_file in
          Lwt.fail exn)

(* Print the locations of some errors in a command entered in ProofGeneral, as byte offsets into its text [content], for ProofGeneral to highlight.  An error in a file that the command loaded is instead located on the whole command, whose range is [cmdloc] if it was successfully parsed, since offsets into that file mean nothing in the user's buffer.  This includes errors of an "import" that have no location at all, such as when the file (or one that it imports) doesn't exist.  Each location is printed only once, since many errors in a file can be located on the same command. *)
let print_error_locs ~(content : string) ~(cmdloc : Asai.Range.t option) ~(is_import : bool)
    (ds : Reporter.Code.t Asai.Diagnostic.t Bwd.t) =
  let in_command loc =
    let source =
      match Asai.Range.view loc with
      | `Range (s, _) -> s.source
      | `End_of_file p -> p.source in
    match source with
    | `String { title = None; content = c } -> c = content
    | _ -> false in
  let print_loc printed loc =
    let str =
      match Asai.Range.view loc with
      | `Range (s, e) -> Printf.sprintf "%d %d" s.offset e.offset
      | `End_of_file p -> string_of_int p.offset in
    if List.mem str printed then printed
    else (
      Format.printf "%s\n" str;
      str :: printed) in
  ignore
    (Bwd.fold_left
       (fun printed (d : Reporter.Code.t Asai.Diagnostic.t) ->
         let loc =
           match d.explanation.loc with
           | Some loc when in_command loc -> Some loc
           | Some _ -> cmdloc
           | None -> if is_import then cmdloc else None in
         (* Silent errors aren't displayed, so we don't report their locations either. *)
         if Reporter.is_silent d then printed
         else Option.fold ~none:printed ~some:(print_loc printed) loc)
       [] ds)

(* In ProofGeneral interaction mode, the prompt is delimited by formfeeds, and commands are ended by a formfeed on a line by itself.  This prevents any possibility of collision with other input or output.  This doesn't require initialization. *)
let rec interact_pg () : unit =
  Format.printf "\x0C[narya]\x0C\n%!";
  try
    let buf = Buffer.create 20 in
    let atstart = ref true in
    let str = ref "" in
    while !str <> "\x0C\n" do
      Buffer.add_string buf !str;
      let line = read_line () in
      (* Sometimes the command we get has a blank line at the beginning and sometimes it doesn't.  I don't understand why. *)
      if (not !atstart) || line <> "" then (
        str := line ^ "\n";
        atstart := false)
    done;
    let cmd = Buffer.contents buf in
    let holes = ref Emp in
    (* The range of the command, and whether it is an "import", once it has been parsed. *)
    let cmdloc, is_import = (ref None, ref false) in
    Display.modify (fun s -> { s with holes = `With_number });
    Reporter.run
    (* ProofGeneral sets TERM=dumb, but in fact it can display ANSI colors, so we tell Asai to override TERM and use colors unconditionally. *)
      ~emit:(fun d ->
        match d.message with
        | Hole _ ->
            (* The goals are printed after the command finishes, but we have to format them now, since a command like "echo" or "synth" is undone when it finishes, and then its holes no longer exist. *)
            holes := Snoc (!holes, Format.asprintf "%t" (Reporter.Code.default_text d.message))
        | _ -> Reporter.display ~use_ansi:true ~output:stdout d)
      ~mortal:(Reporter.display ~use_ansi:true ~output:stdout)
      ~fatal:(fun errs d ->
        let d = Reporter.not_all_silent "proof general command" errs d in
        Reporter.display ~use_ansi:true ~output:stdout d;
        Format.printf "\x0C[errors]\x0C\n%!";
        print_error_locs ~content:cmd ~cmdloc:!cmdloc ~is_import:!is_import (Snoc (errs, d)))
      (fun () ->
        try
          (* This fixes the type theory before parsing the command, if it depends on it. *)
          match Execute.parse_interactive cmd with
          | _, None -> ()
          | prews, Some { value = cmd; loc } ->
              cmdloc := loc;
              is_import := Parser.Command.is_import cmd;
              let offset, newholes = Execute.execute_command cmd in
              let offset = Option.value ~default:0 offset in
              Global.notify_holes ();
              Format.printf "\x0C[goals]\x0C\n%!";
              Mbwd.miter (fun [ h ] -> Format.printf "%s\n\n%!" h) [ !holes ];
              Format.printf "\x0C[data]\x0C\n%!";
              if Parser.Command.parenthesized cmd then Format.printf "parenthesized\n"
              else Format.printf "unparenthesized\n";
              Format.printf "%s\n" (Origin.to_string (Origin.current ()));
              Mlist.miter
                (fun [ (h, s, e) ] -> Format.printf "%d %d %d\n" h (s - offset) (e - offset))
                [ newholes ];
              Format.printf "\x0C[reformat]\x0C\n%!";
              let pcmd, wcmd = Parser.Command.pp_command cmd in
              ToChannel.pretty 1.0 (Display.columns ()) stdout
                (pp_ws `None prews ^^ pcmd ^^ pp_ws `None wcmd)
        with Sys.Break -> Reporter.fatal Break);
    interact_pg ()
  with End_of_file -> ()

let () =
  try
    (* Note that the mode theory is not installed here: the type theory isn't fixed until the "option" command of the first source, if any, has been read.  See Top.install_options. *)
    let use_ansi = if !use_ansi then Some true else None in
    (* In ProofGeneral mode, messages issued while starting up, before the first prompt, are colored like all the later ones (see interact_pg); narya.el puts them in the response buffer. *)
    run_top ?use_ansi:(if !proofgeneral then Some true else use_ansi) ~install_hott:Hott.install
    @@ fun () ->
    (* Note: run_top executes the input files, so here we only have to do the interaction. *)
    Mbwd.miter
      (fun [ file ] ->
        let source : Asai.Range.source =
          if try FileUtil.test Is_file file with _ -> false then `File file
          else `String { title = Some "command line fake-interact"; content = file } in
        let p, src = Parser.Command.Parse.start_parse source in
        Reporter.run
          ~emit:(Reporter.display ?use_ansi ~output:stdout)
          ~mortal:(Reporter.display ?use_ansi ~output:stdout)
          ~fatal:(fun _ d -> Reporter.display ?use_ansi ~output:stdout d)
          (* A fake-interact source is treated as interactive input, so its "option" block, if any, fixes the type theory at the first command that depends on it. *)
          (fun () -> Execute.batch ~block:`Interactive None (ref false) p src `None []))
      [ !fake_interacts ];
    if !interactive then Lwt_main.run (interact ())
    else if !proofgeneral then (
      Sys.catch_break true;
      interact_pg ())
  with Top.Exit -> exit 1
