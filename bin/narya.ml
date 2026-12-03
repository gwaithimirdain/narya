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

type arity = [ `One of string | `Any | `None ]

let usage_msg = "narya [options] <file1> [<file2> ...]"
let interactive = ref false
let proofgeneral = ref false
let show_version = ref false
let install_mode_theory = ref Modal.Trivial.install
let hott_forbidden : string option ref = ref None
let external_ok : arity ref = ref `None
let arity_ok : arity ref = ref `Any
let mode_theories = ref 0
let old_discreteness = ref false
let modes = ref ""
let modalities = ref ""
let modalcells = ref ""

(* Undocumented flag used for testing: interpret a given file or command-line string as if it were entered in interactive mode. *)
let fake_interacts : string Bwd.t ref = ref Emp

(* Undocumented flag used for testing: always display ANSI colors even if the terminal doesn't support them. *)
let use_ansi = ref false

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
    ("-arity", Arg.Set_int arity, "Arity of parametricity (default = 2)");
    ( "-direction",
      Arg.String set_refls,
      "Names for parametricity direction and reflexivity (default = e,refl,Id)" );
    ("-internal", Arg.Set internal, "Set parametricity to internal (default)");
    ("-external", Arg.Clear internal, "Set parametricity to external");
    ( "-parametric",
      Arg.Clear hott,
      "Switch from higher observational type theory (fibrancy) to parametricity" );
    ("-hott", Arg.Set hott_deprecated, "");
    ("-deprecated-discreteness", Arg.Set old_discreteness, "");
    ("-discreteness", Arg.Set old_discreteness, "");
    ("-source-only", Arg.Set source_only, "Load all files from source (ignore compiled versions)");
    ( "-no-write-compiled",
      Arg.Set no_write_compiled,
      "Don't write compiled versions of files (but still load existing ones)" );
    (* Mode theories *)
    ( "-coreflector",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Coreflector.install
              (module Modal.Coreflector.Ordinary : Modal.Coreflector.Variant);
          mode_theories := !mode_theories + 1),
      "Select the coreflector mode theory" );
    ( "-crisp",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Coreflector.install
              (module Modal.Coreflector.Ordinary : Modal.Coreflector.Variant);
          mode_theories := !mode_theories + 1),
      "alias of -coreflector" );
    ( "-discrete-coreflector",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-coreflector";
          external_ok := `One "-discrete-coreflector";
          install_mode_theory :=
            Modal.Coreflector.install
              (module Modal.Coreflector.Discrete : Modal.Coreflector.Variant);
          mode_theories := !mode_theories + 1),
      "Select the discrete coreflector mode theory (requires -parametric, allows -external with -arity 1)"
    );
    ( "-comonad",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Comonad.install (module Modal.Comonad.Ordinary : Modal.Comonad.Variant);
          mode_theories := !mode_theories + 1),
      "Select the comonad mode theory (a non-idempotent comonad ♭, not locally posetal)" );
    ( "-discrete-comonad",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-comonad";
          external_ok := `Any;
          install_mode_theory :=
            Modal.Comonad.install (module Modal.Comonad.Discrete : Modal.Comonad.Variant);
          mode_theories := !mode_theories + 1),
      "Select the discrete comonad mode theory (requires -parametric, allows -external)" );
    ( "-monad",
      Arg.Unit
        (fun () ->
          install_mode_theory := Modal.Monad_theory.install;
          mode_theories := !mode_theories + 1),
      "Select the monad mode theory (a non-idempotent monad ♯, not locally posetal)" );
    ( "-reflector",
      Arg.Unit
        (fun () ->
          install_mode_theory := Modal.Reflector.install;
          mode_theories := !mode_theories + 1),
      "Select the reflector mode theory" );
    ( "-spatial",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Spatial.install (module Modal.Spatial.Ordinary : Modal.Spatial.Variant);
          mode_theories := !mode_theories + 1),
      "Select the spatial mode theory (coreflector ♭ left adjoint to reflector ♯)" );
    ( "-discrete-spatial",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Spatial.install (module Modal.Spatial.Discrete : Modal.Spatial.Variant);
          hott_forbidden := Some "-discrete-spatial";
          mode_theories := !mode_theories + 1),
      "Select the spatial mode theory with discrete coreflector (requires -parametric)" );
    ( "-functor",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Functor.install (module Modal.Functor.Ordinary : Modal.Functor.Variant);
          mode_theories := !mode_theories + 1),
      "Select the functor mode theory" );
    ( "-transparent-functor",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Functor.install (module Modal.Functor.Transparent : Modal.Functor.Variant);
          mode_theories := !mode_theories + 1),
      "Select the transparent functor mode theory" );
    ( "-discrete-functor",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Functor.install (module Modal.Functor.Discrete : Modal.Functor.Variant);
          hott_forbidden := Some "-discrete-functor";
          mode_theories := !mode_theories + 1),
      "Select the functor mode theory with discrete domain mode (requires -parametric)" );
    ( "-composable-functors",
      Arg.Unit
        (fun () ->
          install_mode_theory := Modal.Composable_functors.install;
          mode_theories := !mode_theories + 1),
      "Select the composable functors mode theory" );
    ( "-transformation",
      Arg.Unit
        (fun () ->
          install_mode_theory := Modal.Transformation.install;
          mode_theories := !mode_theories + 1),
      "Select the transformation mode theory (a single 2-cell ○ ⇒ ▱)" );
    ( "-composable-transformations",
      Arg.Unit
        (fun () ->
          install_mode_theory := Modal.Composable_transformations.install;
          mode_theories := !mode_theories + 1),
      "Select the composable transformations mode theory (2-cells ○ ⇒ ▱ ⇒ ▹)" );
    ( "-interchange",
      Arg.Unit
        (fun () ->
          install_mode_theory := Modal.Interchange.install;
          mode_theories := !mode_theories + 1),
      "Select the interchange mode theory (2-cells ▹ ⇒ ◃ and ▸ ⇒ ◂ satisfying interchange)" );
    ( "-adjunction",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Adjunction.install (module Modal.Adjunction.Ordinary : Modal.Adjunction.Variant);
          mode_theories := !mode_theories + 1),
      "Select the adjunction mode theory" );
    ( "-discrete-adjunction",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-adjunction";
          external_ok := `Any;
          install_mode_theory :=
            Modal.Adjunction.install (module Modal.Adjunction.Discrete : Modal.Adjunction.Variant);
          mode_theories := !mode_theories + 1),
      "Select the adjunction mode theory with discrete left adjoint (requires -parametric, allows -external)"
    );
    ( "-coreflection",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Coreflection.install
              (module Modal.Coreflection.Ordinary : Modal.Coreflection.Variant);
          mode_theories := !mode_theories + 1),
      "Select the coreflection mode theory" );
    ( "-discrete-coreflection",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-coreflection";
          external_ok := `One "-discrete-coreflection";
          install_mode_theory :=
            Modal.Coreflection.install
              (module Modal.Coreflection.Discrete : Modal.Coreflection.Variant);
          mode_theories := !mode_theories + 1),
      "Select the discrete coreflection mode theory (requires -parametric, allows -external with -arity 1)"
    );
    ( "-guarded",
      Arg.Unit
        (fun () ->
          install_mode_theory := Modal.Guarded.install;
          mode_theories := !mode_theories + 1),
      "Select the guarded mode theory (coreflection plus a later modality on Type)" );
    ( "-local",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Local.install (module Modal.Local.Ordinary : Modal.Local.Variant);
          mode_theories := !mode_theories + 1),
      "Select the local geometric morphism mode theory" );
    ( "-discrete-local",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-local";
          install_mode_theory :=
            Modal.Local.install (module Modal.Local.Discrete : Modal.Local.Variant);
          mode_theories := !mode_theories + 1),
      "Select the discrete local mode theory (requires -parametric)" );
    ( "-inconsistent-local",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-local";
          install_mode_theory :=
            Modal.Local.install (module Modal.Local.Inconsistent : Modal.Local.Variant);
          mode_theories := !mode_theories + 1),
      "" );
    ( "-tconn",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Tconn.install (module Modal.Tconn.Ordinary : Modal.Tconn.Variant);
          mode_theories := !mode_theories + 1),
      "Select the totally connected geometric morphism mode theory" );
    ( "-discrete-tconn",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-tconn";
          external_ok := `One "-discrete-tconn";
          arity_ok := `One "-discrete-tconn";
          install_mode_theory :=
            Modal.Tconn.install (module Modal.Tconn.Discrete : Modal.Tconn.Variant);
          mode_theories := !mode_theories + 1),
      "Select the discrete tconn mode theory (requires -parametric and -arity 1, allows -external)"
    );
    ( "-cospatial",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Cospatial.install (module Modal.Cospatial.Ordinary : Modal.Cospatial.Variant);
          mode_theories := !mode_theories + 1),
      "Select the cospatial mode theory (reflector ♯ left adjoint to coreflector ♭)" );
    ( "-discrete-cospatial",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-cospatial";
          external_ok := `One "-discrete-cospatial";
          arity_ok := `One "-discrete-cospatial";
          install_mode_theory :=
            Modal.Cospatial.install (module Modal.Cospatial.Discrete : Modal.Cospatial.Variant);
          mode_theories := !mode_theories + 1),
      "Select the cospatial mode theory with discrete coreflector (requires -parametric and -arity 1, allows -external)"
    );
    ( "-ambiflector",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Ambiflector.install
              (module Modal.Ambiflector.Ordinary : Modal.Ambiflector.Variant);
          mode_theories := !mode_theories + 1),
      "Select the ambiflector mode theory (♮ is both a reflector and a coreflector)" );
    ( "-discrete-ambiflector",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-ambiflector";
          arity_ok := `One "-discrete-ambiflector";
          install_mode_theory :=
            Modal.Ambiflector.install
              (module Modal.Ambiflector.Discrete : Modal.Ambiflector.Variant);
          mode_theories := !mode_theories + 1),
      "Select the ambiflector mode theory with nonparametric ♮ (requires -parametric and -arity 1)"
    );
    ( "-ambiflection",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Ambiflection.install
              (module Modal.Ambiflection.Ordinary : Modal.Ambiflection.Variant);
          mode_theories := !mode_theories + 1),
      "Select the ambiflection mode theory (△ and □ are each both a reflector and a coreflector)" );
    ( "-discrete-ambiflection",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-ambiflection";
          arity_ok := `One "-discrete-ambiflection";
          install_mode_theory :=
            Modal.Ambiflection.install
              (module Modal.Ambiflection.Discrete : Modal.Ambiflection.Variant);
          mode_theories := !mode_theories + 1),
      "Select the ambiflection mode theory with nonparametric Disc (requires -parametric and -arity 1)"
    );
    ( "-gwpt",
      Arg.Unit
        (fun () ->
          install_mode_theory :=
            Modal.Gwpt.install (module Modal.Gwpt.Ordinary : Modal.Gwpt.Variant);
          mode_theories := !mode_theories + 1),
      "Select the geometrically well-pointed topos mode theory" );
    ( "-discrete-gwpt",
      Arg.Unit
        (fun () ->
          hott_forbidden := Some "-discrete-gwpt";
          external_ok := `Any;
          install_mode_theory :=
            Modal.Gwpt.install (module Modal.Gwpt.Discrete : Modal.Gwpt.Variant);
          mode_theories := !mode_theories + 1),
      "Select the discrete gwpt mode theory (requires -parametric, allows -external)" );
    ( "-dtt",
      Unit
        (fun () ->
          hott := false;
          arity := 1;
          refl_char := 'd';
          refl_names := [];
          internal := false;
          external_ok := `One "-dtt";
          arity_ok := `One "-dtt";
          hott_forbidden := Some "-dtt";
          install_mode_theory :=
            Modal.Tconn.install (module Modal.Tconn.Discrete : Modal.Tconn.Variant);
          mode_theories := !mode_theories + 1),
      "Abbreviation for -parametric -arity 1 -direction d -external -discrete-tconn" );
    ("-modes", Arg.Set_string modes, "set the names of modes");
    ("-modalities", Arg.Set_string modalities, "set the names of modalities");
    ("-modalcells", Arg.Set_string modalcells, "set the names of modal cells");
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
  (match (!hott, !hott_forbidden) with
  | true, Some thy ->
      Printf.fprintf stderr "%s requires -parametric\n" thy;
      exit 1
  | _ -> ());
  if (not !internal) && !hott then (
    Printf.fprintf stderr "-external requires -parametric\n";
    exit 1);
  (if not !internal then
     match (!external_ok, !arity) with
     | `None, _ ->
         Printf.fprintf stderr "-external requires a compatible mode theory";
         exit 1
     | `One _, 1 -> ()
     | `One str, _ ->
         Printf.fprintf stderr "%s and -external require -arity 1" str;
         exit 1
     | `Any, _ -> ());
  (match (!arity_ok, !arity) with
  | `One _, 1 -> ()
  | `One str, _ ->
      Printf.fprintf stderr "%s requires -arity 1\n" str;
      exit 1
  | _ -> ());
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
          match Command.parse_single str with
          | _, Some cmd ->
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

let print_error_locs (d : Reporter.Code.t Asai.Diagnostic.t) =
  match d.explanation.loc with
  | Some loc -> (
      match Asai.Range.view loc with
      | `Range (s, e) -> Format.printf "%d %d\n" s.offset e.offset
      | `End_of_file p -> Format.printf "%d\n" p.offset)
  | None -> ()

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
    Display.modify (fun s -> { s with holes = `With_number });
    Reporter.run
    (* ProofGeneral sets TERM=dumb, but in fact it can display ANSI colors, so we tell Asai to override TERM and use colors unconditionally. *)
      ~emit:(fun d ->
        match d.message with
        | Hole _ -> holes := Snoc (!holes, d.message)
        | _ -> Reporter.display ~use_ansi:true ~output:stdout d)
      ~mortal:(Reporter.display ~use_ansi:true ~output:stdout)
      ~fatal:(fun errs d ->
        let d = Reporter.not_all_silent "proof general command" errs d in
        Reporter.display ~use_ansi:true ~output:stdout d;
        Format.printf "\x0C[errors]\x0C\n%!";
        (* Silent errors aren't displayed, so we don't report their locations either. *)
        Mbwd.miter
          (fun [ d ] -> if not (Reporter.is_silent d) then print_error_locs d)
          [ Snoc (errs, d) ])
      (fun () ->
        try
          match Command.parse_single cmd with
          | _, None -> ()
          | prews, Some cmd ->
              let offset, newholes = Execute.execute_command cmd in
              let offset = Option.value ~default:0 offset in
              Global.notify_holes ();
              Format.printf "\x0C[goals]\x0C\n%!";
              Mbwd.miter
                (fun [ h ] ->
                  Reporter.Code.default_text h Format.std_formatter;
                  Format.printf "\n\n%!")
                [ !holes ];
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

(* Whether a user-supplied name is usable as a single identifier token: nonempty, not starting with an underscore or a digit, and containing no dots or whitespace (which the lexer would split into separate tokens). *)
let valid_name s =
  s <> ""
  && s.[0] <> '_'
  && (not (s.[0] >= '0' && s.[0] <= '9'))
  && (not (String.contains s '.'))
  && not (String.exists (fun c -> c = ' ' || c = '\t' || c = '\n' || c = '\r') s)

(* The distinct elements that appear more than once in a list. *)
let duplicates names =
  let seen = Hashtbl.create 16 and dups = Hashtbl.create 16 in
  List.iter
    (fun n -> if Hashtbl.mem seen n then Hashtbl.replace dups n () else Hashtbl.add seen n ())
    names;
  Hashtbl.fold (fun n () acc -> n :: acc) dups []

(* Whether the nonempty string [s] can be written as a concatenation of one or more of the strings in [parts]. *)
let is_concatenation s parts =
  let parts = List.filter (fun p -> p <> "") parts in
  let n = String.length s in
  let dp = Array.make (n + 1) false in
  dp.(0) <- true;
  for i = 1 to n do
    List.iter
      (fun p ->
        let lp = String.length p in
        if i >= lp && dp.(i - lp) && String.sub s (i - lp) lp = p then dp.(i) <- true)
      parts
  done;
  n > 0 && dp.(n)

(* Sanity-check the names supplied on the command line for renaming modes, modalities, and modal cells.  The three list arguments are the user-supplied names (empty if that kind was not renamed); the effective names of each kind (user-supplied ones plus any left at their defaults) are read back from the installed mode theory.  Because renaming is all-or-nothing per kind, checks that could be triggered by a theory's default names are only run for the kinds the user actually renamed. *)
let check_names modes modalities modalcells =
  let errors = ref [] in
  let err fmt = Printf.ksprintf (fun s -> errors := s :: !errors) fmt in
  (* 6. All user-supplied names must be valid single identifiers. *)
  List.iter
    (fun (kind, names) ->
      List.iter
        (fun name ->
          if not (valid_name name) then err "%s name '%s' is not a valid identifier" kind name)
        names)
    [ ("mode", modes); ("modality", modalities); ("modal cell", modalcells) ];
  (* 1. No user-supplied name may be a reserved word.  This is essential for modes, which appear in term position; we apply it to modalities and cells too, since a keyword there would also confuse the lexer. *)
  List.iter
    (fun (kind, names) ->
      List.iter
        (fun name ->
          if Option.is_some (Lexer.get_reserved_word name) then
            err "%s name '%s' is a reserved word" kind name)
        names)
    [ ("mode", modes); ("modality", modalities); ("modal cell", modalcells) ];
  let eff_modalities = Modal.Modality.all_names () in
  let eff_cells = Modal.Modalcell.all_names () in
  (* Deduplicated cell names, for the cross-checks below that would otherwise report a duplicated name once per occurrence. *)
  let uniq_cells = List.sort_uniq compare eff_cells in
  (* 7. No two modes may share a name. *)
  if modes <> [] then
    List.iter
      (fun n -> err "duplicate mode name '%s'" n)
      (duplicates (List.map fst (Modal.Mode.all ())));
  (* 2. No two modalities may share a name. *)
  if modalities <> [] then
    List.iter (fun n -> err "duplicate modality name '%s'" n) (duplicates eff_modalities);
  (* 3. No two modal cells may share a name. *)
  if modalcells <> [] then
    List.iter (fun n -> err "duplicate modal cell name '%s'" n) (duplicates eff_cells);
  (* 4. No modal cell may share a name with a modality, since the two are mixed in the parsing and printing of keys. *)
  if modalities <> [] || modalcells <> [] then
    List.iter
      (fun c ->
        if List.mem c eff_modalities then err "modal cell name '%s' is also a modality name" c)
      uniq_cells;
  (* 5. When modalities are printed as single characters with no separators, a modal cell name that is a concatenation of modality names would be ambiguous. *)
  if modalcells <> [] && Modal.Modality.one_char () then
    List.iter
      (fun c ->
        if (not (List.mem c eff_modalities)) && is_concatenation c eff_modalities then
          err
            "modal cell name '%s' is a concatenation of modality names, which is ambiguous when modalities are single characters"
            c)
      uniq_cells;
  match List.rev !errors with
  | [] -> ()
  | errs ->
      List.iter (fun s -> Printf.fprintf stderr "invalid name: %s\n" s) errs;
      exit 1

let () =
  try
    let modes = List.filter (fun x -> x <> "") (String.split_on_char ',' !modes) in
    let modalities = List.filter (fun x -> x <> "") (String.split_on_char ',' !modalities) in
    let modalcells = List.filter (fun x -> x <> "") (String.split_on_char ',' !modalcells) in
    !install_mode_theory modes modalities modalcells;
    check_names modes modalities modalcells;
    let use_ansi = if !use_ansi then Some true else None in
    run_top ?use_ansi ~install_hott:Hott.install @@ fun () ->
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
          (fun () -> Execute.batch None (ref false) p src `None []))
      [ !fake_interacts ];
    if !interactive then Lwt_main.run (interact ())
    else if !proofgeneral then (
      Sys.catch_break true;
      interact_pg ())
  with Top.Exit -> exit 1
