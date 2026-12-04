open Bwd

(* The "options" of a Narya session are the flags that determine its type theory: parametricity and its arity and direction, internal vs. external, the mode theory together with any renaming of its modes, modalities, and cells, and its possible discreteness.  These are distinguished from the *display* options (see Display), which only affect how output is printed and can be changed at any time with a "display" command, and from the *execution* options (like -source-only and the list of input files), which are properties of an invocation rather than of the code.

   Because the internal design doesn't allow the type theory to change partway through a run, the options must be fixed before any code is checked.  They can be specified in three ways: by command-line flags, by an "option" command at the beginning of a source, or by defaulting.  Every specification is *complete*: the absence of a "parametric" setting in an "option" command asserts higher observational type theory just as positively as its presence asserts parametricity, and the absence of a "modal" setting asserts the trivial mode theory; likewise for the absence of the corresponding command-line flags, if any are given.  A *file* with no "option" command at all specifies the default theory, while a string executed with -e or entered interactively that has none specifies nothing, accepting whatever theory is in force.  All the specifications encountered in a single run must be the same.

   Thus a file is self-describing: running "narya foo.ny" uses the theory that foo.ny declares, and loading foo.ny from another file, or editing it in ProofGeneral, uses that same theory.  Command-line flags remain available but are deprecated, and when any file is loaded they can only agree with it or conflict with it. *)

module Theories = Modal.Theories
module Modality = Modal.Modality

(* A complete specification of a type theory. *)
type t = {
  (* Whether we are doing higher observational type theory (fibrancy) rather than parametricity. *)
  hott : bool;
  arity : int;
  refl_char : char;
  refl_names : string list;
  internal : bool;
  theory : Theories.name;
  (* Renamings of the modes, modalities, and modal cells of the mode theory.  Empty means "leave them all at their defaults"; renaming is all-or-nothing per kind. *)
  modes : string list;
  modalities : string list;
  modalcells : string list;
  (* Transparencies of individual generating modalities, overriding the defaults that the mode theory gives them.  Sorted by name, so that the same set of overrides always compares equal however it was written. *)
  transparencies : (string * Modality.transparency) list;
}

let defaults =
  {
    hott = true;
    arity = 2;
    refl_char = 'e';
    refl_names = [ "refl"; "Id"; "ap" ];
    internal = true;
    theory = Theories.trivial;
    modes = [];
    modalities = [];
    modalcells = [];
    transparencies = [];
  }

(* What one setting of an "option" command specifies.  The settings are bundled into packages rather than being individually selectable: a "parametric" setting specifies the arity, the direction names, and internality all at once, and a "modal" setting specifies the mode theory together with any renaming of its modes, modalities, and cells.  This is because those settings are not independent -- some mode theories are compatible only with certain arities, or only with external parametricity -- so allowing a file to specify one without the others would suggest a polymorphism that doesn't exist.  An abbreviation like "dtt" specifies both packages. *)
type parametric = { arity : int; refl_char : char; refl_names : string list; internal : bool }

type modal = {
  mode_theory : Theories.name;
  (* The direction of parametricity named by a "discrete" clause, which must be the one declared by the "parametric" setting. *)
  discrete : char option;
  mode_names : string list;
  modality_names : string list;
  modalcell_names : string list;
  (* Sorted by modality name. *)
  modality_transparencies : (string * Modality.transparency) list;
}

type setting = { parametric : parametric option; modal : modal option }

(* Fill in the packages specified by some settings, which must specify each package at most once, with the defaults for those they don't specify. *)
let of_settings (parametric : parametric option) (modal : modal option) : t =
  let t =
    match parametric with
    | None -> defaults
    | Some { arity; refl_char; refl_names; internal } ->
        { defaults with hott = false; arity; refl_char; refl_names; internal } in
  match modal with
  | None -> t
  | Some m ->
      {
        t with
        theory = m.mode_theory;
        modes = m.mode_names;
        modalities = m.modality_names;
        modalcells = m.modalcell_names;
        transparencies = m.modality_transparencies;
      }

(* Descriptions of the individual fields, for reporting disagreements.  Each entry gives the name of the field, how to display one of its values, and how to extract it from a specification. *)
type field = Field : string * ('a -> string) * (t -> 'a) -> field

let show_parametric b = if b then "higher observational type theory" else "parametricity"
let show_int = string_of_int
let show_char c = String.make 1 c
let show_names xs = if xs = [] then "(none)" else String.concat "," xs
let show_internal b = if b then "internal" else "external"

let show_transparencies xs =
  if xs = [] then "(none)"
  else String.concat "," (List.map (fun (m, t) -> m ^ "=" ^ Modality.string_of_transparency t) xs)

let fields =
  [
    Field ("theory", show_parametric, fun t -> t.hott);
    Field ("arity", show_int, fun t -> t.arity);
    Field ("direction letter", show_char, fun t -> t.refl_char);
    Field ("reflexivity names", show_names, fun t -> t.refl_names);
    Field ("parametricity", show_internal, fun t -> t.internal);
    Field ("mode theory", Theories.to_string, fun t -> t.theory);
    Field ("mode names", show_names, fun t -> t.modes);
    Field ("modality names", show_names, fun t -> t.modalities);
    Field ("modal cell names", show_names, fun t -> t.modalcells);
    Field ("modality transparencies", show_transparencies, fun t -> t.transparencies);
  ]

(* The ways in which two specifications disagree.  Each disagreement names the field and both values, the first one's first.  An empty list means they are the same. *)
let disagreements (t1 : t) (t2 : t) : string list =
  List.filter_map
    (fun (Field (name, show, get)) ->
      if get t1 <> get t2 then
        Some (Printf.sprintf "%s (%s vs. %s)" name (show (get t1)) (show (get t2)))
      else None)
    fields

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
  if t.arity < 0 || t.arity > 9 then err "arity %d is outside the supported range [0,9]" t.arity;
  if t.hott then begin
    if t.arity <> 2 then err "higher observational type theory requires arity 2";
    if not t.internal then err "external parametricity requires 'option parametric'"
  end;
  Option.iter
    (fun (e : Theories.entry) ->
      if e.requires_parametric && t.hott then
        err "the %s mode theory requires 'option parametric'" (Theories.to_string t.theory);
      (if not t.internal then
         match (e.external_ok, t.arity) with
         | `None, _ ->
             err "external parametricity requires a compatible mode theory, not %s"
               (Theories.to_string t.theory)
         | `One, 1 | `Any, _ -> ()
         | `One, _ ->
             err "the %s mode theory with external parametricity requires arity 1"
               (Theories.to_string t.theory));
      match (e.arity_ok, t.arity) with
      | `One, 1 | `Any, _ -> ()
      | `One, _ -> err "the %s mode theory requires arity 1" (Theories.to_string t.theory))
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
