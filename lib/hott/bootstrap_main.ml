open Core

(* Called as "bootstrap outfile", this bootstraps higher observational type theory alone.  With "-arity n", it instead bootstraps it with an added direction of parametricity of arity n, with the letter given by "-letter" (default p), which is internal unless "-external" is given, in the mode theory named by "-theory" (default trivial, which can also be given without an added direction), and discrete for that mode theory if "-discrete" is given.  Narya includes these as precompiled templates for common type theories (see Hott).  With "-print" it only prints the source of the bootstrap. *)
let () =
  let arity = ref None
  and letter = ref 'p'
  and external_ = ref false
  and theory = ref None
  and discrete = ref false
  and print_only = ref false
  and ofile = ref None in
  let usage =
    "usage: bootstrap [-arity n [-letter c] [-external] [-discrete]] [-theory 'name ...'] (-print | outfile)"
  in
  Arg.parse
    [
      ("-arity", Arg.Int (fun n -> arity := Some n), "arity of the added direction");
      ( "-letter",
        Arg.String
          (fun s ->
            if String.length s = 1 then letter := s.[0]
            else raise (Arg.Bad "-letter takes a letter")),
        "letter of the added direction" );
      ("-external", Arg.Set external_, "make the direction external");
      ( "-theory",
        Arg.String (fun s -> theory := Some (String.split_on_char ' ' s)),
        "the mode theory, as the words of its name" );
      ("-discrete", Arg.Set discrete, "make the mode theory discrete for the direction");
      ("-print", Arg.Set print_only, "only print the source of the bootstrap");
    ]
    (fun f -> ofile := Some f)
    usage;
  let options =
    match !arity with
    | None -> Options.defaults
    | Some arity ->
        let o =
          Options.add_direction Options.defaults
            { letter = !letter; names = []; arity; internal = not !external_ } in
        { o with discrete = (if !discrete then [ !letter ] else []) } in
  let options = { options with theory = Option.value ~default:options.theory !theory } in
  match (!print_only, !ofile) with
  | true, _ -> Bootstrap.print options
  | false, Some ofile -> Bootstrap.run options ofile
  | false, None ->
      prerr_endline usage;
      exit 1
