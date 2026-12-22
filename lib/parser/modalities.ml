open Bwd
open Core.Reporter
open PPrint
open Asai.Range
open Util
open Modal
open Notation
open Print
open Range

(* Printing and parsing functions for modalities.  We work with:

   1. Modality terms, which are application spines of modality generator names as identifiers.
   2. Modality names, which are lists of strings (perhaps with whitespace and locations).  These result from processing of modality terms and are passed in raw terms to typechecking.
   3. Modalities, i.e. elements of [Modality.t].  These come only from terms that have already been typechecked and then unparsed.
*)

(* Extract a total location for a modality name from locations for each of its generator pieces. *)
let locate_modality : 'a located list -> 'a located list located =
 fun modality ->
  let rec last = function
    | [] -> None
    | [ x ] -> Some x
    | _ :: xs -> last xs in
  match last modality with
  | None -> locate_opt None []
  | Some l -> locate_opt (Range.merge_opt (List.hd modality).loc l.loc) modality

(* Get a modality name from a modality term, with their locations.  If processing, we want to extract only the names and not the whitespace (including comments), whereas if retaining information that may be reformatted we need to keep the whitespace; thus the first argument is generally either [fst] or [Fun.id]. *)
let get_modality : type lt ls rt rs a.
    (string * Whitespace.t list -> a) -> (lt, ls, rt, rs) parse located -> a located list located =
 fun f m ->
  let rec go : type lt ls rt rs. (lt, ls, rt, rs) parse located -> a located Bwd.t =
   fun { value; loc } ->
    with_loc loc @@ fun () ->
    match value with
    | App { fn; arg; _ } ->
        with_loc arg.loc @@ fun () ->
        let x =
          match arg.value with
          | Ident ([ x ], wsx) -> (x, wsx)
          | _ -> fatal (Parse_error "invalid modality") in
        Snoc (go fn, locate_opt arg.loc (f x))
    | Ident ([ x ], wsx) -> Snoc (Emp, locate_opt loc (f (x, wsx)))
    | _ -> fatal (Parse_error "invalid modality") in
  locate_modality (Bwd.to_list (go m))

(* Remove the whitespace and locations from a modality name that was gotten with them. *)
let modality_strings modality =
  List.map (fun ({ value = m, _; loc = _ } : _ Asai.Range.located) -> m) modality

(* Remove the whitespace from a located modality name that was gotten with it. *)
let process_modality modality =
  locate_opt modality.loc
    (List.map
       (fun ({ value = m, _; loc } : _ Asai.Range.located) -> locate_opt loc m)
       modality.value)

(* In a typed binder of a user notation, a placeholder can be written in place of a modality name, meaning that the binder can have any modality.  We store it as if it were a modality with this name, which can't be the name of an actual modality since identifiers can't begin with an underscore. *)
let any_modality = "_"

(* Print a modality name between a colon and a bar.  A single name is attached to the colon and bar without spaces, as is a composite one if all generators are single characters and there are no comments between them (in which case its names are run together too); otherwise the names of a composite are spaced out.  This is similar to doing an inverse of [get_modality] and then printing the application spine, but all in one step.  Often we pass the result of [get_modality] to this function, which may seem redundant, but it has the effect of uniformizing by removing unnecessary internal spaces that the user may have written. *)
let pp_modality =
 fun wscolon m wsbar ->
  match m with
  | [] -> pp_ws `Nobreak wscolon ^^ pp_ws `None wsbar
  | [ ({ value = m, ws; loc = _ } : _ located) ] ->
      pp_ws `None wscolon
      ^^ utf8string m
      ^^ pp_ws `None ws
      ^^ Token.pp (Op "|")
      ^^ pp_ws `Nobreak wsbar
  | ms ->
      let separated () =
        group
          (pp_ws `Nobreak wscolon
          ^^ concat_map
               (fun ({ value = x, ws; loc = _ } : _ located) -> utf8string x ^^ pp_ws `Break ws)
               ms
          ^^ Token.pp (Op "|")
          ^^ pp_ws `Nobreak wsbar) in
      (* If modalities have one-character names, then we print them all run together without spaces, unless there is nontrivial whitespace (a comment or blank line) in between some of them.  (A single newline is trivial, since pp_ws would print it as a space anyway, so it would be lost on reformatting and the result would not be idempotent.) *)
      if Modality.one_char () then
        let exception Modality_whitespace in
        try
          pp_ws `None wscolon
          ^^ concat_map
               (fun ({ value = x, ws; loc = _ } : _ located) ->
                 if Whitespace.is_trivial ws then utf8string x
                 else raise_notrace Modality_whitespace)
               ms
          ^^ Token.pp (Op "|")
          ^^ pp_ws `Nobreak wsbar
        with Modality_whitespace -> separated ()
      else separated ()

(* Build a modality term from the name of a nonidentity modality. *)
let unparse_modality_strings : string list -> observation = function
  | [] -> fatal (Anomaly "identity modality in unparse_modality_strings")
  | x :: xs ->
      Term
        (List.fold_left
           (fun fn y ->
             unlocated
               (App
                  {
                    fn;
                    arg = unlocated (Ident ([ y ], []));
                    left_ok = No.le_refl No.plus_omega;
                    right_ok = No.le_refl No.plus_omega;
                  }))
           (unlocated (Ident ([ x ], [])))
           xs)

let unparse_modality_name : type dom f mode. (dom, f, mode) Modality.t -> observation =
 fun fm -> unparse_modality_strings (Modality.name fm)
