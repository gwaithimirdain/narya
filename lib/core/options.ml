open Bwd
open Origin

(* The "options" of a Narya session are the flags that determine its type theory: the directions of parametricity added to higher observational type theory, with their arities, names, and externality, the mode theory together with any renaming of its modes, modalities, and cells, and its possible discreteness.  These are distinguished from the *display* options (see Display), which only affect how output is printed and can be changed at any time with a "display" command, and from the *execution* options (like -source-only and the list of input files), which are properties of an invocation rather than of the code.

   Because the internal design doesn't allow the type theory to change partway through a run, the options must be fixed before any code is checked.  They can be specified in three ways: by command-line flags, by an "option" command at the beginning of a source, or by defaulting.  Every specification is *complete*: the absence of "parametric" settings in an "option" command asserts that there are no directions of parametricity other than that of higher observational type theory, just as positively as their presence asserts that there are those directions, and the absence of a "modal" setting asserts the trivial mode theory; likewise for the absence of the corresponding command-line flags, if any are given.  A *file* with no "option" command at all specifies the default theory, while a string executed with -e or entered interactively that has none specifies nothing, accepting whatever theory is in force.  All the specifications encountered in a single run must be the same.

   (Currently, for backward compatibility, a file with no option command inherits the options from the command line or from its importing file; but this is deprecated.)

   Thus a file is self-describing: running "narya foo.ny" uses the theory that foo.ny declares, and loading foo.ny from another file, or editing it in ProofGeneral, uses that same theory.  Command-line flags remain available but are deprecated, and when any file is loaded they can only agree with it or conflict with it. *)

module Theories = Modal.Theories
module Modality = Modal.Modality

(* A direction of parametricity added to higher observational type theory, which is always present.  Its letter names it in dimensions and degeneracies, and it has a list of names for its reflexivity degeneracy, an arity, and an externality. *)
type direction = { letter : char; names : string list; arity : int; internal : bool }

(* The letter and reflexivity names of the direction of higher observational type theory, which can't be used by added directions. *)
let hott_letter = 'e'
let hott_names = [ "refl"; "Id"; "ap" ]

(* A complete specification of a type theory. *)
type t = {
  (* The added directions of parametricity, sorted by letter, so that the same set of them compares equal however they were written. *)
  directions : direction list;
  (* Mode theory *)
  theory : Theories.name;
  (* The letters of the directions that the mode theory's discrete modes are discrete for, sorted.  This is nonempty exactly when the mode theory requires parametricity. *)
  discrete : char list;
  (* Renamings of the modes, modalities, and modal cells of the mode theory.  Empty means "leave them all at their defaults"; renaming is all-or-nothing per kind.  These aren't part of the type theory: they only affect how the source that specifies them writes its modes, modalities, and cells, so two specifications that differ only in them agree (see [disagreements]). *)
  modes : string list;
  modalities : string list;
  modalcells : string list;
  (* Transparencies of individual generating modalities, overriding the defaults that the mode theory gives them.  A name that several of them share applies to all of them, unless qualified by a source and target mode.  Sorted by name, so that the same set of overrides always compares equal however it was written. *)
  transparencies : (Modality.gen_name * Modality.transparency) list;
}

let defaults =
  {
    directions = [];
    theory = Theories.trivial;
    discrete = [];
    modes = [];
    modalities = [];
    modalcells = [];
    transparencies = [];
  }

(* Add a direction, keeping them sorted by letter.  Whether its letter is new is checked by [validate]. *)
let add_direction (t : t) (d : direction) : t =
  {
    t with
    directions = List.stable_sort (fun x y -> compare x.letter y.letter) (d :: t.directions);
  }

(* A mode theory that requires parametricity, but isn't a discrete variant selected by a "discrete" clause naming its directions, is discrete for all of them. *)
let complete (t : t) : t =
  match Theories.find t.theory with
  | Some e when e.requires_parametric && t.discrete = [] ->
      { t with discrete = List.map (fun d -> d.letter) t.directions }
  | _ -> t

(* Descriptions of the individual fields, for reporting disagreements.  Each entry gives the name of the field, how to display one of its values, and how to extract it from a specification. *)
type 'r field = Field : string * ('a -> string) * ('r -> 'a) -> 'r field

let show_int = string_of_int
let show_names xs = if xs = [] then "(none)" else String.concat "," xs
let show_internal b = if b then "internal" else "external"
let show_letters xs = if xs = [] then "(none)" else String.concat "," (List.map (String.make 1) xs)

let show_transparencies xs =
  if xs = [] then "(none)"
  else
    String.concat ","
      (List.map
         (fun (m, t) -> Modality.string_of_gen_name m ^ "=" ^ Modality.string_of_transparency t)
         xs)

let fields : t field list =
  [
    Field ("directions", show_letters, fun t -> List.map (fun d -> d.letter) t.directions);
    Field ("mode theory", Theories.to_string, fun t -> t.theory);
    Field ("discrete directions", show_letters, fun t -> t.discrete);
    Field ("modality transparencies", show_transparencies, fun t -> t.transparencies);
  ]

(* The fields of a direction, which are compared only between directions with the same letter. *)
let direction_fields : direction field list =
  [
    Field ("arity", show_int, fun d -> d.arity);
    Field ("reflexivity names", show_names, fun d -> d.names);
    Field ("parametricity", show_internal, fun d -> d.internal);
  ]

(* The ways in which two specifications disagree.  Each disagreement names the field and both values, the first one's first.  An empty list means they are the same.  The renamings are ignored, but the transparencies are compared as they are, keyed by name; to compare specifications that give different names, the caller should first key their transparencies by the default names (see Execute.canonical). *)
let disagreements (t1 : t) (t2 : t) : string list =
  let differ name show x1 x2 =
    if x1 <> x2 then Some (Printf.sprintf "%s (%s vs. %s)" name (show x1) (show x2)) else None in
  List.filter_map (fun (Field (name, show, get)) -> differ name show (get t1) (get t2)) fields
  @ List.concat_map
      (fun d1 ->
        match List.find_opt (fun d2 -> d2.letter = d1.letter) t2.directions with
        | Some d2 ->
            List.filter_map
              (fun (Field (name, show, get)) ->
                differ (Printf.sprintf "%s of direction %c" name d1.letter) show (get d1) (get d2))
              direction_fields
        | None -> [])
      t1.directions

(* Check that a complete specification is internally consistent. *)
let validate (t : t) : (unit, string list) result =
  let errors = ref Emp in
  let err fmt = Printf.ksprintf (fun s -> errors := Snoc (!errors, s)) fmt in
  let entry =
    match Theories.find t.theory with
    | Some e -> Some e
    | None ->
        err "unknown mode theory '%s'" (Theories.to_string t.theory);
        None in
  (* The directions must have distinct letters, other than that of higher observational type theory, and distinct names, other than its names. *)
  let _ =
    List.fold_left
      (fun (letters, names) d ->
        if d.letter = hott_letter then
          err "direction %c is that of higher observational type theory" d.letter
        else if List.mem d.letter letters then err "duplicate direction %c" d.letter;
        if d.arity < 0 || d.arity > 9 then
          err "arity %d of direction %c is outside the supported range [0,9]" d.arity d.letter;
        let names =
          List.fold_left
            (fun names x ->
              if List.mem x hott_names then
                err "name %s of direction %c is a name of higher observational type theory" x
                  d.letter
              else if x = "sym" then err "name %s of direction %c is reserved" x d.letter
              else if List.mem x names then err "duplicate reflexivity name %s" x;
              x :: names)
            names d.names in
        (d.letter :: letters, names))
      ([], []) t.directions in
  let direction c = List.find_opt (fun d -> d.letter = c) t.directions in
  List.iter
    (fun c ->
      if c = hott_letter then
        err "the direction of higher observational type theory can't be discrete"
      else if Option.is_none (direction c) then err "discrete direction %c is not declared" c)
    t.discrete;
  Option.iter
    (fun (e : Theories.entry) ->
      if e.requires_parametric && t.discrete = [] then
        err "the %s mode theory requires 'option parametric'" (Theories.to_string t.theory);
      if (not e.requires_parametric) && t.discrete <> [] then
        err "the %s mode theory is not discrete" (Theories.to_string t.theory);
      List.iter
        (fun d ->
          if not d.internal then
            match (e.external_ok, d.arity) with
            | `None, _ ->
                err "external parametricity requires a compatible mode theory, not %s"
                  (Theories.to_string t.theory)
            | `One, 1 | `Any, _ -> ()
            | `One, _ ->
                err "the %s mode theory with external parametricity requires arity 1"
                  (Theories.to_string t.theory))
        t.directions;
      List.iter
        (fun c ->
          match (e.arity_ok, Option.map (fun d -> d.arity) (direction c)) with
          | `One, Some n when n <> 1 ->
              err "the %s mode theory requires arity 1" (Theories.to_string t.theory)
          | _ -> ())
        t.discrete)
    entry;
  match !errors with
  | Emp -> Ok ()
  | Snoc _ -> Error (Bwd.to_list !errors)

(* Marshaling, for recording in compiled files which options they were compiled under. *)
let marshal chan (t : t) = Marshal.to_channel chan t []
let unmarshal chan = (Util.Istream.unmarshal chan : t)

(* The options in force for the current run, or None if they haven't been fixed yet.  They are fixed just before the first command that isn't an "option" command. *)
let current : t option ref = ref None
let installed () = !current
let set_installed t = current := Some t

(* Reading the options is an error before they are fixed; every caller runs during typechecking, which happens after. *)
let get () =
  match !current with
  | Some t -> t
  | None -> failwith "type theory options not yet fixed"

(* Whether the option block of the current source -- its "option" command, if any, which must come before any command that depends on the type theory -- is still open, and if not, what closed it.  This is versioned so that each file has its own, and interactive instants inherit it from the previous one.

   Interactively, what closed it matters, because the block can be closed by commands that have since been undone, as when ProofGeneral retracts a whole buffer.  Then an "option" command at the start isn't misplaced, though the type theory can't change any more.  The block is closed by an "option" command ([`Option]), or by a command that depends on the type theory ([`Command]).  Since an "option" command and a query (such as "echo") don't move to a new instant, after either of them we are still at the same instant but the block wasn't closed by an undone command; and ProofGeneral doesn't tell us when it retracts a query, so it might still precede a later "option" command.  So a query that succeeds after closing the block marks it as closed by a query ([`Query]). *)
let state : [ `Open | `Closed of [ `Option | `Command | `Query ] ] Versioned.t =
  Versioned.make ~default:(fun () -> `Open) ~inherit_values:true
