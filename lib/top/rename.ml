open Parser
open Core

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

(* Sanity-check the names used to rename modes, modalities, and modal cells.  The three list arguments are the user-supplied names (empty if that kind was not renamed); the effective names of each kind (user-supplied ones plus any left at their defaults) are read back from the installed mode theory, so this must be called *after* installing it.  Because renaming is all-or-nothing per kind, checks that could be triggered by a theory's default names are only run for the kinds the user actually renamed. *)
let check_names loc modes modalities modalcells transparencies =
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
  (* 8. A transparency can only be given for a modality that the mode theory actually generates. *)
  List.iter
    (fun (m, _) ->
      if not (List.mem m eff_modalities) then
        err "no generating modality named '%s', so it has no transparency" m)
    transparencies;
  match List.rev !errors with
  | [] -> ()
  | errs -> Reporter.fatal ?loc (Invalid_options errs)
