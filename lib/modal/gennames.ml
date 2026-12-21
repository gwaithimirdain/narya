(* The names of the generating modes, modalities, and modal cells of the installed mode theory.

   Generators are identified by their index, in the order they were generated within each kind, and their identity doesn't depend on their names.  A mode theory gives each generator a default name, and specifies which of them the user can rename, and in what order the renamings are listed (see [slots]).  A [Gennames.t] is a complete assignment of names to the generators: the defaults, overridden by some renamings.  Different sources can use different ones, so the one in force is supplied by the caller through [set_provider]; until a provider is set, or if it has none, the defaults are used. *)

open Bwd
open Util
module StringMap = Map.Make (String)

(* The kinds of generators that can be named. *)
type kind = [ `Mode | `Modality | `Cell ]

(* The default names of all the generators of each kind, in order of generation, filled in as they are generated.  If installing a mode theory fails, they are restored. *)
module Defaults = struct
  let modes : string Dynarray.t = Rollback.dynarray (Dynarray.create ())
  let modalities : string Dynarray.t = Rollback.dynarray (Dynarray.create ())
  let cells : string Dynarray.t = Rollback.dynarray (Dynarray.create ())
end

(* The generators of each kind that the user can rename, by index, in the order that their new names are listed. *)
type slots = { mode_slots : int list; modality_slots : int list; cell_slots : int list }

let no_slots = { mode_slots = []; modality_slots = []; cell_slots = [] }
let slots : slots ref = Rollback.ref no_slots
let set_slots s = slots := s

type t = {
  (* The name of each generator, by index. *)
  modes : string array;
  modalities : string array;
  cells : string array;
  (* The index of the mode with each name.  If two modes have the same name (which [Rename.check_names] forbids for user-supplied names), the later one wins. *)
  mode_index : int StringMap.t;
  (* The indices of the generating modalities and modal cells with each name, in order of generation.  Several modalities can share a name, as long as no two of them share a source or a target (see [Rename.check_names]), since a modality name is always resolved knowing either its source or its target.  Similarly, several modal cells can share a name as long as no two of them have vertical targets one of which is a suffix of the other, since a key is resolved knowing its horizontal source and the locks at the end of the context, which its vertical target must match. *)
  modality_index : int list StringMap.t;
  cell_index : int list StringMap.t;
  (* Whether all generating modality names are single characters, so that composites can be written with their generators run together.  This is so for the default names of all the mode theories; for renamed ones it is so if all the new names are. *)
  one_char : bool;
}

let index_of names =
  let map = ref StringMap.empty in
  Array.iteri (fun i n -> map := StringMap.add n i !map) names;
  !map

let indices_of names =
  let map = ref StringMap.empty in
  Array.iteri
    (fun i n ->
      map := StringMap.update n (fun is -> Some (Snoc (Option.value is ~default:Emp, i))) !map)
    names;
  StringMap.map Bwd.to_list !map

let is_exactly_one_utf8_char s =
  let len = String.length s in
  if len = 0 then false
  else
    let dec = String.get_utf_8_uchar s 0 in
    Uchar.utf_decode_is_valid dec && Uchar.utf_decode_length dec = len

(* Assign the given new names to the renameable generators of one kind, leaving the others at their defaults.  An empty list of new names leaves them all at their defaults; otherwise there must be exactly one for each renameable generator. *)
let rename_kind kind defaults slots renamings =
  let names = Dynarray.to_array defaults in
  match renamings with
  | [] -> Ok names
  | _ when List.compare_lengths slots renamings <> 0 -> Error (kind, List.length slots)
  | _ ->
      List.iter2 (fun i name -> names.(i) <- name) slots renamings;
      Ok names

(* The names, among the keys of an index of generators of some kind, that it gives to two generators that couldn't be told apart when resolving a name.  A name is resolved knowing some of the modes at the boundary of the generator, such as its source or its target; each of [modes] gives one of these, as the index of that mode, for a generator by index.  Two generators with the same name conflict if any of these are the same for both. *)
let conflicting (index : int list StringMap.t) (modes : (int -> int) list) : string list =
  let has_duplicates xs = List.compare_lengths (List.sort_uniq Int.compare xs) xs <> 0 in
  Bwd.to_list
    (StringMap.fold
       (fun name is acc ->
         if List.exists (fun mode -> has_duplicates (List.map mode is)) modes then Snoc (acc, name)
         else acc)
       index Emp)

let build modes modalities cells one_char =
  {
    modes;
    modalities;
    cells;
    mode_index = index_of modes;
    modality_index = indices_of modalities;
    cell_index = indices_of cells;
    one_char;
  }

(* A complete assignment of names, given the renamings of each kind, or the kinds for which the wrong number of new names is given. *)
let make ~modes ~modalities ~cells : (t, (kind * int) list) Result.t =
  let { mode_slots; modality_slots; cell_slots } = !slots in
  match
    ( rename_kind `Mode Defaults.modes mode_slots modes,
      rename_kind `Modality Defaults.modalities modality_slots modalities,
      rename_kind `Cell Defaults.cells cell_slots cells )
  with
  | Ok modes', Ok modalities', Ok cells' ->
      Ok (build modes' modalities' cells' (List.for_all is_exactly_one_utf8_char modalities))
  | m, n, c ->
      Error
        (List.filter_map
           (function
             | Ok _ -> None
             | Error k -> Some k)
           [ m; n; c ])

(* The default names, recomputed only when generators have been added or removed since they were last computed. *)
let default_cache : (int * int * int * t) option ref = ref None

let default () =
  let lengths =
    Dynarray.(length Defaults.modes, length Defaults.modalities, length Defaults.cells) in
  match !default_cache with
  | Some (m, n, c, t) when (m, n, c) = lengths -> t
  | _ ->
      let t =
        build
          (Dynarray.to_array Defaults.modes)
          (Dynarray.to_array Defaults.modalities)
          (Dynarray.to_array Defaults.cells)
          true in
      let m, n, c = lengths in
      default_cache := Some (m, n, c, t);
      t

(* The source of the names in force.  It's set by the parser, which stores the names used by each source in its scope. *)
let provider : (unit -> t option) ref = ref (fun () -> None)
let set_provider f = provider := f

let current () =
  match !provider () with
  | Some t -> t
  | None -> default ()
