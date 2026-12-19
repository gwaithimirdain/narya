open Util
open Core
open Origin
module Trie = Yuujinchou.Trie

module Param : sig
  type data =
    [ `Constant of Constant.t | `Notation of User.prenotation * User.notation ]
    * Asai.Range.t option

  type tag = unit
  type hook = unit
  type context = unit
end

module Mod : sig
  include module type of Yuujinchou.Modifier.Make (Param)

  val union :
    ?prefix:Trie.bwd_path ->
    ?context:Param.context ->
    (Param.data, Param.tag) Trie.t ->
    (Param.data, Param.tag) Trie.t ->
    (Param.data, Param.tag) Trie.t

  val union_subtree :
    ?prefix:Trie.bwd_path ->
    ?context:Param.context ->
    (Param.data, Param.tag) Trie.t ->
    Trie.path * (Param.data, Param.tag) Trie.t ->
    (Param.data, Param.tag) Trie.t

  val union_singleton :
    ?prefix:Trie.bwd_path ->
    ?context:Param.context ->
    (Param.data, Param.tag) Trie.t ->
    Trie.path * (Param.data * Param.tag) ->
    (Param.data, Param.tag) Trie.t

  val union_root :
    ?prefix:Trie.bwd_path ->
    ?context:Param.context ->
    (Param.data, Param.tag) Trie.t ->
    Param.data * Param.tag ->
    (Param.data, Param.tag) Trie.t
end

type trie = (Param.data, Param.tag) Trie.t
type t

val set_theory_names : trie -> unit
val rename_prefixes : (string * string) list -> trie -> trie
val include_theory_names : unit -> unit
val set_gennames : Modal.Gennames.t -> unit
val resolve : Trie.path -> (Param.data * Param.tag) option
val modify_export : ?context_export:Param.context -> Param.hook Yuujinchou.Language.t -> unit

val export_visible :
  ?context_modifier:Param.context ->
  ?context_export:Param.context ->
  Param.hook Yuujinchou.Language.t ->
  unit

val include_subtree :
  ?context_modifier:Param.context ->
  ?context_visible:Param.context ->
  ?context_export:Param.context ->
  ?modifier:Param.hook Yuujinchou.Language.t ->
  Trie.path * (Param.data, Param.tag) Trie.t ->
  unit

val import_subtree :
  ?context_modifier:Param.context ->
  ?context_visible:Param.context ->
  ?modifier:Param.hook Yuujinchou.Language.t ->
  Trie.path * (Param.data, Param.tag) Trie.t ->
  unit

val get_visible : unit -> trie
val get_export : unit -> trie
val set_visible : trie -> unit
val start_section : string list -> unit
val end_section : unit -> string list option
val count_sections : unit -> int
val lookup : Trie.path -> Constant.t option
val find_data : ('a * 'c, 'b) Trie.t -> 'a -> Trie.path option
val name_of : Constant.t -> Trie.path
val define : ?loc:Asai.Range.t -> Trie.path -> Constant.t
val define_notation : User.prenotation -> ?loc:Asai.Range.t -> Trie.path -> User.key list
val check_name : Trie.path -> Asai.Range.t option -> unit

module Situation : sig
  val get : unit -> Situation.t
  val left_closeds_at : Origin.t -> (No.plus_omega, No.strict) Notation.entry
  val left_closeds : unit -> (No.plus_omega, No.strict) Notation.entry
  val tighters_at : Origin.t -> ('tight, 'strict) No.iinterval -> ('tight, 'strict) Notation.entry
  val tighters : ('tight, 'strict) No.iinterval -> ('tight, 'strict) Notation.entry
  val left_opens_at : Origin.t -> Token.t -> No.interval option
  val left_opens : Token.t -> No.interval option
  val unparse : Situation.PrintKey.t -> User.notation option
  val add : ('left, 'tight, 'right) Notation.notation -> unit
  val add_with_print : User.notation -> unit

  (* How to print something, without adding anything to the trees that parse. *)
  val add_print : User.notation -> unit

  (* The binary notation that iterated successors of a non-numeral are written with: "suc. (suc. x)"
     prints as "x+2" when "+" is registered here.  Printing only; nothing parses to a constructor
     by it. *)
  val set_successor : User.notation -> unit
  val successor : unit -> User.notation option
  val add_user : User.prenotation -> User.notation * User.key list
end

val to_channel :
  Out_channel.t -> (Param.data, Param.tag) Trie.t -> Marshal.extern_flags list -> unit

val from_istream : Istream.t -> (File.t -> File.t) -> (Param.data, Param.tag) Trie.t
