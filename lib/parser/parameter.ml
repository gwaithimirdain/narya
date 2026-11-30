open PPrint
open Util.Perhaps
open Print
open Modalities

(* A [some Parameter.t] is a parameter that can occur in a definition, which can have multiple variables and a type that is an arbitrary term, and is in parentheses, or in braces if it is implicit.  A [none Parameter.t] is a typed binder that appears in a notation pattern, which has only one variable, is always explicit, and in which the type must also be a variable. *)

type 'p t = {
  implicit : [ `Explicit | `Implicit ];
  wslparen : Whitespace.t list;
  names :
    ((string option * Whitespace.t list) list, string * Whitespace.t list, 'p) Perhaps.or_else;
  wscolon : Whitespace.t list;
  modality : (string * Whitespace.t list) Asai.Range.located list Asai.Range.located;
  wsbar : Whitespace.t list;
  ty : (Notation.wrapped_parse, string * Whitespace.t list, 'p) Perhaps.or_else;
  wsrparen : Whitespace.t list;
}

let pp : type p. Whitespace.t list option -> p t -> PPrint.document * Whitespace.t list =
 fun prews -> function
  | { implicit; wslparen; names; modality; wsbar; wscolon; ty; wsrparen } ->
      let names =
        match names with
        | Some names -> names
        | Else (name, ws) -> [ (Some name, ws) ] in
      let pnames, wnames =
        List.fold_left
          (fun (accum, prews) (name, wsname) ->
            (accum ^^ group (optional (pp_ws `Break) prews ^^ pp_var name), Some wsname))
          (empty, None) names in
      ( group
          (optional (pp_ws `Break) prews
          ^^ group
               (Token.pp (if implicit = `Implicit then LBrace else LParen)
               ^^ pp_ws `None wslparen
               ^^ group pnames
               ^^ optional (pp_ws `Break) wnames)
          ^^ Token.pp Colon
          ^^ pp_modality wscolon modality.value wsbar
          ^^ (match ty with
            | Some ty -> pp_complete_term ty `None
            | Else (name, ws) -> utf8string name ^^ pp_ws `None ws)
          ^^ Token.pp (if implicit = `Implicit then RBrace else RParen)),
        wsrparen )
