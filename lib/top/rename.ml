open Bwd
open Parser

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

(* Check the user's renamings, given the assignment of names that they result in, returning the problems found. *)
let check_names (names : Modal.Gennames.t) modes modalities modalcells transparencies =
  let errors = ref Emp in
  let err fmt = Printf.ksprintf (fun s -> errors := Snoc (!errors, s)) fmt in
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
  let eff_modalities = Array.to_list names.modalities in
  let eff_cells = Array.to_list names.cells in
  (* Deduplicated cell names, for the cross-checks below that would otherwise report a duplicated name once per occurrence. *)
  let uniq_cells = List.sort_uniq compare eff_cells in
  (* 7. No two modes may share a name. *)
  if modes <> [] then
    List.iter (fun n -> err "duplicate mode name '%s'" n) (duplicates (Array.to_list names.modes));
  (* 2. No two modalities with the same name may share a source or a target, since a modality name is resolved knowing one or the other.  Modalities with different sources and targets, such as coreflectors on different modes, can share a name.  A mode theory's default names can do this too, so we check them even if the user didn't rename the modalities. *)
  List.iter
    (fun n -> err "modalities named '%s' share a source or target" n)
    (Modal.Modality.conflicting_names names);
  (* 3. Similarly, no two modal cells with the same name may have vertical targets one of which is a suffix of the other (which requires them to share a horizontal source), since a key is resolved knowing its horizontal source and the locks at the end of the context, which its vertical target must match.  This is also checked for the default names. *)
  List.iter
    (fun n -> err "modal cells named '%s' have overlapping vertical targets" n)
    (Modal.Modalcell.conflicting_names names);
  (* 4. No modal cell may share a name with a modality, since the two are mixed in the parsing and printing of keys. *)
  if modalities <> [] || modalcells <> [] then
    List.iter
      (fun c ->
        if List.mem c eff_modalities then err "modal cell name '%s' is also a modality name" c)
      uniq_cells;
  (* 5. When modalities are printed as single characters with no separators, a modal cell name that is a concatenation of modality names would be ambiguous. *)
  if modalcells <> [] && names.one_char then
    List.iter
      (fun c ->
        if (not (List.mem c eff_modalities)) && is_concatenation c eff_modalities then
          err
            "modal cell name '%s' is a concatenation of modality names, which is ambiguous when modalities are single characters"
            c)
      uniq_cells;
  (* 8. No modality may have the name that is used to display identity modalities.  This includes composites, when they are printed with their generators run together. *)
  let identity = Modal.Modality.identity_name in
  if modalities <> [] then
    if List.mem identity eff_modalities then
      err "modality name '%s' is reserved for identity modalities" identity
    else if names.one_char && is_concatenation identity eff_modalities then
      err "'%s' is a concatenation of modality names, but is reserved for identity modalities"
        identity;
  (* 9. Similarly, no modal cell may have the name that is used to display identity cells.  Composites are not an issue, since they are never run together. *)
  if modalcells <> [] && List.mem Modal.Modalcell.identity_name eff_cells then
    err "modal cell name '%s' is reserved for identity cells" Modal.Modalcell.identity_name;
  (* 10. A transparency can only be given for a modality that the mode theory actually generates, with the source and target that it is qualified by, if any. *)
  List.iter
    (fun ((m : Modal.Modality.gen_name), _) ->
      if List.is_empty (Modal.Modality.gens_of_name names m) then
        match m.modes with
        | Some (src, tgt) when List.mem m.name eff_modalities ->
            err "no generating modality named '%s' from %s to %s, so it has no transparency" m.name
              src tgt
        | _ -> err "no generating modality named '%s', so it has no transparency" m.name)
    transparencies;
  Bwd.to_list !errors

(* Make the assignment of names to the generators of the installed mode theory that results from the user's renamings of its modes, modalities, and modal cells (each empty if that kind was not renamed), checking them for sanity, and that the given transparencies are for modalities that exist under those names.  The effective names of each kind (user-supplied ones plus any left at their defaults) are only known once the mode theory has been generated, so this must be called *after* installing it; but it doesn't change the installed theory.  Because renaming is all-or-nothing per kind, checks that could be triggered by a theory's default names are mostly only run for the kinds the user actually renamed; but default modality and cell names can overload, so we check that they do so legally. *)
let make_names (theory : Modal.Theories.name) modes modalities modalcells transparencies :
    (Modal.Gennames.t, string list) Result.t =
  match Modal.Gennames.make ~modes ~modalities ~cells:modalcells with
  | Error kinds ->
      Error
        (List.map
           (fun (kind, n) ->
             Printf.sprintf "wrong number of %s names for %s mode theory (need %d)"
               (match kind with
               | `Mode -> "mode"
               | `Modality -> "modality"
               | `Cell -> "modal cell")
               (Modal.Theories.to_string theory) n)
           kinds)
  | Ok names -> (
      match check_names names modes modalities modalcells transparencies with
      | [] -> Ok names
      | errs -> Error errs)
