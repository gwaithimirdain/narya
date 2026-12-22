open Bwd
open Core
open Top

(* If an interactive "import" fails because of errors in a file, or in a file that it imports, then
   the user can fix the errors and repeat the same command, without restarting Narya.  A cram test
   can check that repeating the command reports the errors again if they haven't been fixed, but
   here we modify the file in between, as an editor would during a session. *)

let write name contents =
  Out_channel.with_open_text name (fun chan -> Out_channel.output_string chan contents)

(* Execute a command as in interactive mode, returning whether it succeeded. *)
let succeeds content =
  let failed = ref false in
  Reporter.run
    ~emit:(fun _ -> ())
    ~mortal:(fun _ -> ())
    ~fatal:(fun _ _ -> failed := true)
    (fun () ->
      let p, src = Parser.Command.Parse.start_parse (`String { Asai.Range.title = None; content }) in
      Execute.batch ~block:`Interactive None failed p src `None []);
  not !failed

let expect what b =
  if not b then (
    print_endline ("failed: " ^ what);
    exit 1)

(* A command that succeeds just when "b" is in scope, and unlike "echo b" doesn't print anything. *)
let uses_b = "def usesb : Type ≔ let x ≔ b in Type"

let () =
  let dir = Filename.temp_file "narya-retry-import" "" in
  Sys.remove dir;
  Sys.mkdir dir 0o700;
  Sys.chdir dir;
  write "good.ny" "axiom C : Type\n";
  write "lib.ny" "import \"good\"\naxiom A : Type\ndef a : A := Type\n";
  write "user.ny" "import \"lib\"\naxiom b : A\n";
  inputs := Emp;
  run_top ~use_ansi:false @@ fun () ->
  expect "first import fails" (not (succeeds "import \"user\""));
  expect "second import fails" (not (succeeds "import \"user\""));
  expect "failed import is undone" (not (succeeds uses_b));
  (* Any of the files involved can be modified. *)
  write "good.ny" "axiom D : Type\n";
  write "lib.ny" "import \"good\"\naxiom A : Type\naxiom a : A\naxiom d : D\n";
  expect "import succeeds once fixed" (succeeds "import \"user\"");
  expect "successful import is available" (succeeds uses_b);
  (* A file that is already loaded successfully is remembered when a later command fails. *)
  expect "other command fails" (not (succeeds "import \"nonexistent\""));
  write "lib.ny" "axiom A : Type\n";
  expect "modified library is noticed" (not (succeeds "import \"user\""))
