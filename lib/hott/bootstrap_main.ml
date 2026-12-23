open Core

(* Called as "bootstrap outfile", this bootstraps higher observational type theory alone.  Each "-arity n" adds a direction of parametricity of arity n, which is internal unless followed by "-external" (before any further "-arity"), and discrete for the mode theory if followed by "-discrete".  The directions are given the letters p, q, r, … in order.  The mode theory is named by "-theory" (default trivial).  Narya includes these as precompiled templates for common type theories (see Hott).  With "-print" it only prints the source of the bootstrap. *)
let () =
  let first_letter = 'p' in
  let max_directions = Char.code 'z' - Char.code first_letter + 1 in
  let options = ref Options.defaults
  (* The last direction given, to which "-external" and "-discrete" apply. *)
  and last : Options.direction option ref = ref None
  and print_only = ref false
  and ofile = ref None in
  let add_direction arity =
    let n = List.length !options.directions in
    if n >= max_directions then raise (Arg.Bad "too many directions");
    let d : Options.direction =
      { letter = Char.chr (Char.code first_letter + n); names = []; arity; internal = true } in
    options := Options.add_direction !options d;
    last := Some d in
  let with_last flag f () =
    match !last with
    | Some d -> options := f !options d
    | None -> raise (Arg.Bad (flag ^ " must follow the -arity of a direction")) in
  let set_external (o : Options.t) (d : Options.direction) : Options.t =
    {
      o with
      directions =
        List.map
          (fun (x : Options.direction) ->
            if x.letter = d.letter then { x with internal = false } else x)
          o.directions;
    } in
  let set_discrete (o : Options.t) (d : Options.direction) : Options.t =
    { o with discrete = List.sort_uniq compare (d.letter :: o.discrete) } in
  let usage =
    "usage: bootstrap [-arity n [-external] [-discrete]]... [-theory 'name ...'] (-print | outfile)"
  in
  Arg.parse
    [
      ("-arity", Arg.Int add_direction, "add a direction of this arity");
      ( "-external",
        Arg.Unit (with_last "-external" set_external),
        "make the preceding direction external" );
      ( "-discrete",
        Arg.Unit (with_last "-discrete" set_discrete),
        "make the mode theory discrete for the preceding direction" );
      ( "-theory",
        Arg.String (fun s -> options := { !options with theory = String.split_on_char ' ' s }),
        "the mode theory, as the words of its name" );
      ("-print", Arg.Set print_only, "only print the source of the bootstrap");
    ]
    (fun f -> ofile := Some f)
    usage;
  let options = !options in
  match (!print_only, !ofile) with
  | true, _ -> Bootstrap.print options
  | false, Some ofile -> Bootstrap.run options ofile
  | false, None ->
      prerr_endline usage;
      exit 1
