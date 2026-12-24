open Effect
open Effect.Deep
open Bwd
open Util
open Modal
open Dim
open Asai.Diagnostic
open Format
open Energy

(* In order to display terms and suchlike in Asai messages, we utilize a double indirection.  Firstly, displaying a term requires "unparsing" it to a parse tree and then printing the parse tree, but parse trees and unparsing aren't defined until the Parser library, which is loaded after Core.  (Displaying a value additionally requires reading it back into a term, which is defined later in Core.)  For this reason, we introduce a wrapper type "printable" that can contain a term, value, etc.  Since terms and values haven't been defined yet in this file, we make "printable" an extensible variant, so they can be added later (in the module Printable) after they are defined.  (They also have to be bundled with their context.) *)

type printable = ..

type printable +=
  | PUnit : printable
  | PInt : int -> printable
  | PString : string -> printable
  | PConstant of Constant.t
  | PMeta : ('mode, 'x, 'b, 's) Meta.t -> printable
  | PField : 'i Field.t -> printable
  | PModality : ('dom, 'mode, 'cod) Modality.t -> printable
  | PConstr : Constr.label -> printable
  | PAnd : printable * printable -> printable

(* Similarly, an oracle installed with Check.Oracle reports its failures with a code of its own, but
   what those codes are is up to the client that installs it.  So "oracle_error" is an extensible
   variant too, extended by that client with a tag for each way its oracle can fail.  Narya can't
   say anything about a tag it's never heard of, so its own display of Oracle_failed says only that
   an oracle failed; a client that cares (and only a client can) reports its own errors itself. *)

type oracle_error = ..

(* A client of Narya may also have errors of its own to report, which arise from how it builds the
   terms it hands to Narya rather than from anything Narya checks.  Rather than Narya having a code
   for each of them, "extern_error" is an extensible variant that the client extends with a tag for
   each, and the Extern code wraps such a tag together with a code and text that Narya displays for
   it, since Narya can't say anything about a tag it's never heard of.  They all share the same short
   code, which the client's code is appended to as a suffix, so they don't clash with Narya's own codes. *)

type extern_error = ..

(* The function that actually does the work of printing a "printable" will be defined in Parser.Unparse.  But we need to be able to "call" that function in this file to define "default_text" that converts structured messages to text.  Thus, in this file we define a mutable global variable to contain that function, starting with a dummy function, and call its value to print "printable"s; then in Parser.Unparse we will set the value of that variable after defining the function it should contain. *)

(* In addition, in Asai messages are emitted by performing an effect or raising an exception that carries with it the data of a function of type "formatter -> unit", which is then called by the handler Reporter.run to format the message text as part of a larger display formatting.  This causes problems if we define our printing functions naively, since it means that any effects performed by the formatting function (such as looking up names in a Yuujinchou Scope) will take place in the context of the handler, not that where the message was invoked, and hence in the wrong scope.  To deal with this, we ensure that the printable values are converted to PPrint documents directly in "default_text", before they are passed to Asai. *)

let printer : (printable -> PPrint.document) ref =
  ref (fun _ -> raise (Failure "print not set (hint: Parser.Unparse must be loaded)"))

let print pr = !printer pr

let print_to_string pr =
  let buf = Buffer.create 5 in
  PPrint.ToBuffer.pretty 1.0 70 buf (!printer pr);
  Buffer.contents buf

(* Now the function that Asai carries around is basically just PPrint.ToFormatter.pretty.  It's important to know exactly what this does, although it's not described precisely in the PPrint documentation: it converts all newlines to pp_force_newline and all spaces to pp_print_space.  Note that the latter is a break hint, allowing Format to break the line!  This is not what we want; the spaces in PPrint's output are supposed to be spaces, and only the newlines in PPrint's output should be newlines.  I think the only solution, short of modifying PPrint, is to surround it in a Format hbox, which causes all break hints to never split the line.  It does still respect force_newline, of course, so this should do what we want.  *)
let pp_printed ppf x =
  pp_open_hbox ppf ();
  PPrint.ToFormatter.pretty 1.0 (pp_get_margin ppf ()) ppf x;
  pp_close_box ppf ()

(* Some helpful printing functions *)

let string_of_dim0 dim =
  let str = string_of_dim dim in
  if str = "" then "0" else str

let pp_needed_dim got ppf = function
  | Needed_dim needed ->
      Format.fprintf ppf "%s does not factor through %s" (string_of_dim0 got)
        (string_of_dim0 needed)
  | Needed_count n ->
      Format.fprintf ppf "%s has fewer than %d direction%s" (string_of_dim0 got) n
        (if n = 1 then "" else "s")

let record_or_codata : type s et. (s, et) eta -> string = function
  | Eta -> "record"
  | Noeta -> "codata"

(* Unequalities *)

module Unequal = struct
  type t =
    | Constants of Constant.t * Constant.t
    | Constrs of Constr.label * Constr.label
    | Metas : ('m1, 'a1, 'b1, 's1) Meta.t * ('m2, 'a2, 'b2, 's2) Meta.t -> t
    | Fields : 'i1 Field.t * 'i2 Field.t -> t
    | Variables of printable * printable
    | Cells : ('x1, 'm1, 'n1, 'y1) Modalcell.t * ('x2, 'm2, 'n2, 'y2) Modalcell.t -> t
    | Terms of printable * printable
    | Heads of t

  let rec printables : t -> string * printable * printable = function
    | Constants (c1, c2) -> ("constants", PConstant c1, PConstant c2)
    | Constrs (c1, c2) -> ("constructors", PConstr c1, PConstr c2)
    | Metas (m1, m2) -> ("metavariables", PMeta m1, PMeta m2)
    | Fields (f1, f2) -> ("fields", PString (Field.to_string f1), PString (Field.to_string f2))
    | Variables (v1, v2) -> ("variables", v1, v2)
    | Cells (mu1, mu2) ->
        ("cells", PString (Modalcell.to_string mu1), PString (Modalcell.to_string mu2))
    | Terms (t1, t2) -> ("terms", t1, t2)
    | Heads p ->
        let str, p1, p2 = printables p in
        ("head " ^ str, p1, p2)
end

module Code = struct
  type t =
    | Parse_error : string -> t
    | Encoding_error : t
    | Parsing_ambiguity : string list -> t
    | No_relative_precedence : string * string -> t
    | Invalid_variable : string list -> t
    | Invalid_numeral : string -> t
    | Invalid_constr : string -> t
    | Invalid_field : string -> t
    | Invalid_degeneracy : string -> t
    | Not_enough_lambdas : int -> t
    | Zero_dimensional_cube_abstraction : string -> t
    | Mismatched_dimensions_in_cube_abstraction : 'm D.t * 'n D.t -> t
    | Noncube_abstraction_in_higher_dimensional_match : 'n D.t -> t
    | Not_enough_arguments_to_function : t
    | Not_enough_arguments_to_instantiation : t
    | Not_enough_arguments_to_constructor : t
    | Type_not_fully_instantiated : string * 'n D.pos -> t
    | Instantiating_zero_dimensional_type : printable -> t
    | Unequal_synthesized_type : {
        expected : printable;
        got : printable;
        which : string option;
        why : Unequal.t;
      }
        -> t
    | Unequal_synthesized_boundary : {
        face : ('a, 'b) sface;
        got : printable;
        expected : printable;
        why : Unequal.t;
      }
        -> t
    | Not_enough_domains : 'a D.t -> t
    | Invalid_higher_function : string -> t
    | Invalid_higher_letonly : string -> t
    | Invalid_nullary_application : t
    | Expected_nullary_application : t
    | Checking_tuple_at_degenerated_record : printable -> t
    | Missing_field_in_tuple : 'i Field.t * ('e, 's, 'i, 'r) pbij option -> t
    | Missing_method_in_comatch : 'i Field.t * ('e, 's, 'i, 'r) pbij option -> t
    | Extra_field_in_tuple : string option -> t
    | Extra_method_in_comatch : (string * string list) -> t
    | Invalid_field_in_tuple : t
    | Duplicate_field_in_tuple : string -> t
    | Tuple_pattern_at_nonrecord : printable -> t
    | Missing_field_in_tuple_pattern : string -> t
    | Extra_field_in_tuple_pattern : string option -> t
    | Duplicate_method_in_codata : 'i Field.t -> t
    | Lower_and_higher_methods_in_codata : string -> t
    | Duplicate_field_in_record : 'i Field.t -> t
    | Invalid_method_in_comatch : t
    | Duplicate_method_in_comatch : string * string list -> t
    | Missing_constructor_in_match : Constr.label -> t
    | Unnamed_variable_in_match : t
    | Checking_lambda_at_nonfunction : printable -> t
    | Checking_tuple_at_nonrecord : printable -> t
    | Choice_mismatch : printable -> t
    | Calc_error : printable -> t
    | No_implicit_goal_arg : printable * printable -> t
    | Comatching_at_noncodata : printable -> t
    | Comatching_at_degenerated_codata : printable -> t
    | No_such_constructor :
        [ `Data of printable | `Nondata of printable | `Other of printable ] * Constr.t
        -> t
    | Wrong_number_of_arguments_to_constructor : Constr.t * int -> t
    | No_such_field :
        [ `Record of ('s, 'et) eta * printable
        | `Nonrecord of printable
        | `Other of printable
        | `Type of printable
        | `Degenerated_record of ('s, 'et) eta ]
        (* We don't require the i's to match, since that might be part of the error. *)
        * [ `Ins of 'i Field.t * ('n, 't, 'i2) insertion
          | `Pbij of 'i Field.t * ('n, 's, 'i, 'r) pbij
          | `Strings of string * int list
          | `Int of int ]
        -> t
    | Wrong_dimension_of_field :
        ('s, 'et) eta
        * printable
        * [ `Field of 'i Field.t | `String of string ]
        * 'used_at D.t
        * 'intrinsic D.t
        * [ `Ins of ('n, 't, 'h) insertion | `Pbij of ('n, 's, 'i2, 'r) pbij | `Ints of int list ]
        -> t
    | Invalid_field_suffix : printable * string * int list * 'evaluation D.t -> t
    | Wrong_dimension_of_constructor : {
        label : Constr.label;
        data : printable;
        intrinsic : 'i D.t;
        used_at : 'n D.t;
      }
        -> t
    | Missing_instantiation_constructor :
        Constr.label * [ `Constr of Constr.label | `Nonconstr of printable ]
        -> t
    | Unequal_indices : printable * printable * Unequal.t -> t
    | Unequal_boundary_argument : {
        face : ('a, 'b) sface;
        got : printable;
        expected : printable;
        why : Unequal.t;
      }
        -> t
    | Unbound_variable : string * (string list * string list) list -> t
    | Undefined_constant : printable -> t
    | Undefined_metavariable : printable -> t
    | Nonsynthesizing : string -> t
    | Low_dimensional_argument_of_degeneracy : {
        name : string;
        needed : needed_dim;
        got : 'b D.t;
      }
        -> t
    | Low_dimensional_type_of_degeneracy : { name : string; needed : needed_dim; got : 'b D.t } -> t
    (* Either there is no argument at all, or it is a placeholder that can't be determined from the type being checked against. *)
    | Missing_argument_of_degeneracy : [ `None | `Placeholder ] * string -> t
    | Applying_nonfunction_nontype : printable * printable -> t
    | Unexpected_implicitness : [ `Implicit | `Explicit ] * string * string -> t
    | Insufficient_dimension : { needed : 'a D.t; got : 'b D.t; which : string } -> t
    | Unimplemented : string -> t
    | Deprecated : string -> t
    | Matching_datatype_has_degeneracy : printable -> t
    | Wrong_number_of_arguments_to_pattern : Constr.t * int -> t
    | Wrong_boundary_of_pattern_variable : int -> t
    | Wrong_number_of_arguments_to_motive : int -> t
    | No_such_constructor_in_match : printable * Constr.label -> t
    | Duplicate_constructor_in_match : Constr.label -> t
    | Duplicate_constructor_in_data : Constr.t -> t
    | Matching_on_nondatatype : printable -> t
    | Matching_wont_refine : string * printable option -> t
    | Split_wont_refine : string -> t
    | Dimension_mismatch : string * 'a D.t * 'b D.t -> t
    | Mode_mismatch :
        [ `User | `Internal ]
        * string
        * 'm1 Mode.t
        * [ `Tgt of string | `Src of string | `Htgt of string | `Hsrc of string ] option
        * 'm2 Mode.t
        -> t
    | Modality_mismatch :
        [ `User | `Internal ] * string * ('a, 'm, 'b) Modality.t * ('c, 'n, 'd) Modality.t
        -> t
    | Unknown_modality : string -> t
    | Overloaded_mode_mismatch :
        string * string * [ `Tgt | `Src ] * Mode.wrapped list * 'm Mode.t
        -> t
    | Noncomposing_modality : string -> t
    | Unknown_modalcell : string -> t
    | Key_mismatch : string list * 'a Modalcell.cod2_wrapped list * ('c, 'p, 'd) Modality.t -> t
    | Letonly_lock_mismatch : ('a, 'm, 'b) Modality.t * ('c, 'p, 'd) Modality.t -> t
    | Modalcell_mismatch : string * ('a, 'm, 'n, 'b) Modalcell.t * ('c, 'r, 's, 'd) Modalcell.t -> t
    | Intangible_modality : ('a, 'm, 'b) Modality.t -> t
    | Nontransparent_window_modality :
        ('a, 'm, 'b) Modality.t
        * Modality.transparency
        * bool
        * [ `Nonrecursive | `Direct | `Recursive | `Unknown ]
        -> t
    (* A branch was omitted, and there is a pattern variable of empty type that would have refuted it, but its modal annotation is not one a match could use as a window. *)
    | Nonrefutable_modal_variable : ('a, 'm, 'b) Modality.t -> t
    | Non_mode_synthesizing : string -> t
    | Invalid_mode_theory : string -> t
    | Nonparametric_mode_degeneracy : string * 'a Mode.t -> t
    | Invalid_variable_face : 'a D.t * string -> t
    | Anomaly : string -> t
    | No_such_level : printable -> t
    (* Raised by Names.lookup when an anonymous self-variable of a record being displayed with field-variable syntax is used directly rather than through a field; caught by the unparser to fall back to self-variable syntax.  A Bug because it should always be caught. *)
    | Self_used : t
    | Redefining_constant : string list -> t
    | Redefining_theory_name : string list -> t
    | Invalid_constant_name : string list * string option -> t
    | Too_many_commands : t
    | Invalid_tightness : string -> t
    | Fixity_mismatch : t
    | Invalid_notation_pattern : string -> t
    | Invalid_notation_symbol : string -> t
    | Invalid_notation_head : string -> t
    | Duplicate_notation_variable : string -> t
    | Unused_notation_variable : string -> t
    | Notation_variable_used_twice : string -> t
    | Unbound_variable_in_notation : string list -> t
    | Head_already_has_notation : string -> t
    | Invalid_notation_binder :
        [ `Typed_var_not_bound of string
        | `Typed_type_bound of string
        | `Too_few_arguments of printable
        | `Arg_arity of string list * string * printable * int * [ `Only of int | `Higher ]
        | `Arg_modality of string * string list * string list * string * printable * string list
        | `Named_modality of string * string list * printable
        | `Placeholder_modality of string * printable * string list
        | `Higher_abstraction of string list * string * printable ]
        -> t
    | Constant_assumed : { name : printable; holes : int } -> t
    | Constant_defined : { names : printable list; holes : int } -> t
    | Hole_solved : int -> t
    | Split_term : PPrint.document -> t
    | Notation_defined : string -> t
    (* Evaluating a term form that exists only for display, such as a potential application, which readback can produce but typechecking never does. *)
    | Evaluating_display_term : string -> t
    | Show : string * printable -> t
    | Comment_end_in_string : t
    | Universe_expected : [ `Check | `Synth ] * string * printable -> t
    | Bare_case_tree_construct : string -> t
    | Wrong_boundary_of_record : int -> t
    | Invalid_constructor_type : Constr.t * (string, Unequal.t) Either.t -> t
    | Invalid_self_variable_type : 'i Field.t * (string, Unequal.t) Either.t -> t
    | Higher_field_in_hott_direction : 'i Field.t -> t
    | Higher_constructor_in_hott_direction : Constr.t * 'i D.t -> t
    | Matching_on_higher_datatype_in_hott_direction : printable * 'n D.t -> t
    | Higher_match_outside_case_tree : printable -> t
    | Missing_constructor_type : Constr.t -> t
    | Missing_higher_constructor_type : Constr.t * 'i D.t -> t
    | Locked_variable : t
    | Hidden_variable : [ `Key | `Lock ] -> t
    | Missing_key : ('dom1, 'mu1, 'cod1) Modality.t * ('dom2, 'mu2, 'cod2) Modality.t -> t
    | Modality_not_sinister : ('dom, 'mu, 'cod) Modality.t -> t
    | Wrong_locking_modality : {
        field : string;
        expected : ('dom1, 'mu1, 'cod1) Modality.t option;
        got : ('dom2, 'mu2, 'cod2) Modality.t option;
      }
        -> t
    (* A modal field whose modality is nonparametric "disappears" at a dimension it filters nontrivially: it cannot be projected there, nor supplied in a tuple/comatch at that dimension. *)
    | Modal_field_filtered_away : string * ('dom, 'mu, 'cod) Modality.t -> t
    (* A component supplied for a field that is filtered away, either labeled with its name or unlabeled and assigned to it by position (in which case it should have been a dot "."). *)
    | Extra_filtered_field_in_tuple :
        [ `Labeled | `Unlabeled ] * 'i Field.t * ('dom, 'mu, 'cod) Modality.t
        -> t
    (* A dot "." component of a tuple, comatch, or tuple pattern assigned to a field that is not filtered away. *)
    | Dot_for_existing_field : string -> t
    | Hole : string * printable -> t
    | No_open_holes : t
    | Open_holes : int -> t
    | Open_holes_remaining : [ `File of string | `String | `Stdin ] -> t
    | Quit : string option -> t
    | Synthesizing_recursion : printable -> t
    | Invalid_synthesized_type : string * printable -> t
    | Unrecognized_attribute : t
    | Display_only_syntax : string -> t
    | Generative_copy : t
    | Invalid_degeneracy_action : string * 'nk D.t * 'n D.t -> t
    | Wrong_number_of_patterns : t
    | Inconsistent_patterns : t
    | Overlapping_patterns : t
    | No_remaining_patterns : t
    | Invalid_refutation : t
    | Duplicate_pattern_variable : string -> t
    | Type_expected : string * printable -> t
    | Circular_import : string list -> t
    | Loading_file : string -> t
    | File_loaded : string * [ `Compiled | `Source ] -> t
    | Library_has_extension : string -> t
    | Library_modified : string -> t
    | Directory_changed : string -> t
    | Invalid_filename : string -> t
    | No_such_file : string -> t
    | Cant_write_compiled_file : string -> t
    | Actions_in_compiled_file : string -> t
    (* Type theory options *)
    | Invalid_option : string * string -> t
    | Conflicting_options : string * string * string list -> t
    | Invalid_options : string list -> t
    | Inherited_options : string -> t
    | Option_not_at_start : t
    | Options_fixed_by_undone : string list -> t
    | Option_clause_conflict : t
    | Discrete_direction : char * [ `Hott | `Undeclared ] -> t
    | Flags_require_parametric : string list -> t
    | Bootstrap_failed : string -> t
    | No_such_hole : int -> t
    | Invalid_split : [ `Term | `Goal ] * string -> t
    | Forbidden_interactive_command : string -> t
    | Not_enough_to_undo : t
    | Commands_undone : int -> t
    | Section_opened : string list -> t
    | Section_closed : string list -> t
    | Invalid_section_name : string list -> t
    | No_such_section : t
    | Display_set : string * string -> t
    | Options_set : Options.t -> t
    | Break : t
    | Dependent : string -> t
    | Fatalize : string -> t
    | No_holes_allowed : [ `Command of string | `File of string | `Other of string ] -> t
    | Invalid_instant : string -> t
    | Oracle_failed : oracle_error -> t
    | Extern : { code : string; text : string; error : extern_error } -> t
    | Invalid_flags : t
    | Typeless_meta : ('mode, 'x, 'b, 's) Meta.t * [ `Let | `Bare ] -> t

  (* If an error is encountered during printing a term, we (meaning the function 'printer' to be defined in Parser.Unparse) call the function supplied by this reader effect and print it as "_UNPRINTABLE".  Usually this is a bug, but sometimes it can happen normally, particularly when accumulating errors: a term involved in a later error might be unprintable due to a previous error.  We make this a reader that supplies a function so that the function can be called at the point of *performing* the effect.  Thus, if we are not in the middle of displaying another message, there can be an outer handler for this effect that supplies the function "fatal", which is called at the point of performing the effect and is therefore inside any inner Reporter.run wrappers rather than the outermost one that just Exits. *)
  module PrintingErrorData = struct
    type nonrec t = t -> unit
  end

  module PrintingError = Algaeff.Reader.Make (PrintingErrorData)

  let () =
    PrintingError.register_printer (function `Read -> Some "unhandled PrintingError.read effect")

  (** The default severity of messages with a particular message code. *)
  let default_severity : t -> Asai.Diagnostic.severity = function
    | Parse_error _ -> Error
    | Encoding_error -> Error
    | Parsing_ambiguity _ -> Error
    | No_relative_precedence _ -> Error
    | Invalid_variable _ -> Error
    | Invalid_numeral _ -> Error
    | Invalid_constr _ -> Error
    | Invalid_field _ -> Error
    | Invalid_degeneracy _ -> Error
    | Not_enough_lambdas _ -> Error
    | Zero_dimensional_cube_abstraction _ -> Error
    | Mismatched_dimensions_in_cube_abstraction _ -> Error
    | Noncube_abstraction_in_higher_dimensional_match _ -> Error
    | Type_not_fully_instantiated _ -> Error
    | Unequal_synthesized_type _ -> Error
    | Unequal_synthesized_boundary _ -> Error
    | Not_enough_domains _ -> Error
    | Invalid_higher_function _ -> Error
    | Invalid_higher_letonly _ -> Error
    | Invalid_nullary_application -> Error
    | Expected_nullary_application -> Error
    | Checking_tuple_at_degenerated_record _ -> Error
    | Missing_field_in_tuple _ -> Error
    | Missing_method_in_comatch _ -> Error
    | Extra_field_in_tuple _ -> Error
    | Extra_method_in_comatch _ -> Error
    | Invalid_field_in_tuple -> Error
    | Duplicate_field_in_tuple _ -> Error
    | Tuple_pattern_at_nonrecord _ -> Error
    | Missing_field_in_tuple_pattern _ -> Error
    | Extra_field_in_tuple_pattern _ -> Error
    | Duplicate_method_in_codata _ -> Error
    | Lower_and_higher_methods_in_codata _ -> Error
    | Duplicate_field_in_record _ -> Error
    | Invalid_method_in_comatch -> Error
    | Duplicate_method_in_comatch _ -> Error
    | Missing_constructor_in_match _ -> Error
    | Unnamed_variable_in_match -> Error
    | Checking_lambda_at_nonfunction _ -> Error
    | Checking_tuple_at_nonrecord _ -> Error
    | Choice_mismatch _ -> Error
    | Calc_error _ -> Error
    | No_implicit_goal_arg _ -> Error
    | Comatching_at_noncodata _ -> Error
    | Comatching_at_degenerated_codata _ -> Error
    | No_such_constructor _ -> Error
    | Wrong_dimension_of_constructor _ -> Error
    | Missing_instantiation_constructor _ -> Error
    | Unequal_indices _ -> Error
    | Unequal_boundary_argument _ -> Error
    | Unbound_variable _ -> Error
    | Undefined_constant _ -> Bug
    | Undefined_metavariable _ -> Bug
    | No_such_field _ -> Error
    | Nonsynthesizing _ -> Error
    | Low_dimensional_argument_of_degeneracy _ -> Error
    | Low_dimensional_type_of_degeneracy _ -> Error
    | Missing_argument_of_degeneracy _ -> Error
    | Not_enough_arguments_to_function -> Error
    | Instantiating_zero_dimensional_type _ -> Error
    | Invalid_variable_face _ -> Error
    | Not_enough_arguments_to_instantiation -> Error
    | Not_enough_arguments_to_constructor -> Error
    | Applying_nonfunction_nontype _ -> Error
    | Unexpected_implicitness _ -> Error
    | Insufficient_dimension _ -> Error
    | Wrong_number_of_arguments_to_constructor _ -> Error
    | Unimplemented _ -> Error
    | Deprecated _ -> Warning
    | Matching_datatype_has_degeneracy _ -> Error
    | Wrong_number_of_arguments_to_pattern _ -> Error
    | Wrong_boundary_of_pattern_variable _ -> Error
    | Wrong_number_of_arguments_to_motive _ -> Error
    | No_such_constructor_in_match _ -> Error
    | Duplicate_constructor_in_match _ -> Error
    | Duplicate_constructor_in_data _ -> Error
    | Matching_on_nondatatype _ -> Error
    | Matching_wont_refine _ -> Hint
    | Split_wont_refine _ -> Hint
    | Nonrefutable_modal_variable _ -> Hint
    | Dimension_mismatch _ -> Bug (* Sometimes Error? *)
    | Mode_mismatch (`Internal, _, _, _, _) -> Bug
    | Mode_mismatch (`User, _, _, _, _) -> Error
    | Modality_mismatch (`Internal, _, _, _) -> Bug
    | Modality_mismatch (`User, _, _, _) -> Error
    | Unknown_modality _ -> Error
    | Overloaded_mode_mismatch _ -> Error
    | Noncomposing_modality _ -> Error
    | Unknown_modalcell _ -> Error
    | Key_mismatch _ -> Error
    | Letonly_lock_mismatch _ -> Error
    | Modalcell_mismatch _ -> Error
    | Intangible_modality _ -> Error
    | Nontransparent_window_modality _ -> Error
    | Non_mode_synthesizing _ -> Error
    | Invalid_mode_theory _ -> Bug
    | Nonparametric_mode_degeneracy _ -> Error
    | Anomaly _ -> Bug
    | No_such_level _ -> Bug
    | Evaluating_display_term _ -> Bug
    | Self_used -> Bug
    | Redefining_constant _ -> Warning
    | Redefining_theory_name _ -> Error
    | Invalid_constant_name _ -> Error
    | Too_many_commands -> Error
    | Invalid_tightness _ -> Error
    | Fixity_mismatch -> Error
    | Invalid_notation_pattern _ -> Error
    | Invalid_notation_symbol _ -> Error
    | Invalid_notation_head _ -> Error
    | Duplicate_notation_variable _ -> Error
    | Unused_notation_variable _ -> Error
    | Notation_variable_used_twice _ -> Error
    | Unbound_variable_in_notation _ -> Error
    | Head_already_has_notation _ -> Warning
    | Invalid_notation_binder _ -> Error
    | Constant_assumed _ -> Info
    | Constant_defined _ -> Info
    | Notation_defined _ -> Info
    | Show _ -> Info
    | Comment_end_in_string -> Warning
    | Universe_expected _ -> Error
    | Bare_case_tree_construct _ -> Hint
    | Wrong_boundary_of_record _ -> Error
    | Invalid_constructor_type _ -> Error
    | Invalid_self_variable_type _ -> Error
    | Higher_field_in_hott_direction _ -> Error
    | Higher_constructor_in_hott_direction _ -> Error
    | Matching_on_higher_datatype_in_hott_direction _ -> Error
    | Higher_match_outside_case_tree _ -> Hint
    | Missing_constructor_type _ -> Error
    | Missing_higher_constructor_type _ -> Error
    | Locked_variable -> Error
    | Hidden_variable _ -> Error
    | Missing_key _ -> Error
    | Modality_not_sinister _ -> Error
    | Wrong_locking_modality _ -> Error
    | Modal_field_filtered_away _ -> Error
    | Extra_filtered_field_in_tuple _ -> Error
    | Dot_for_existing_field _ -> Error
    | Hole _ -> Info
    | No_open_holes -> Info
    | Open_holes _ -> Warning
    | Open_holes_remaining _ -> Error
    | Quit _ -> Info
    | Synthesizing_recursion _ -> Error
    | Invalid_synthesized_type _ -> Error
    | Unrecognized_attribute -> Error
    | Display_only_syntax _ -> Error
    | Generative_copy -> Warning
    | Invalid_degeneracy_action _ -> Bug
    | Wrong_number_of_patterns -> Error
    | Inconsistent_patterns -> Error
    | Overlapping_patterns -> Error
    | No_remaining_patterns -> Bug
    | Invalid_refutation -> Error
    | Duplicate_pattern_variable _ -> Error
    | Type_expected _ -> Error
    | Circular_import _ -> Error
    | Loading_file _ -> Info
    | File_loaded _ -> Info
    | Library_has_extension _ -> Warning
    | Library_modified _ -> Error
    | Directory_changed _ -> Info
    | Invalid_filename _ -> Error
    | No_such_file _ -> Error
    | Cant_write_compiled_file _ -> Warning
    | Actions_in_compiled_file _ -> Warning
    | Invalid_option _ -> Error
    | Conflicting_options _ -> Error
    | Invalid_options _ -> Error
    | Inherited_options _ -> Warning
    | Option_not_at_start -> Error
    | Options_fixed_by_undone _ -> Error
    | Option_clause_conflict -> Error
    | Discrete_direction _ -> Error
    | Flags_require_parametric _ -> Error
    | Bootstrap_failed _ -> Error
    | No_such_hole _ -> Error
    | Invalid_split _ -> Error
    | Hole_solved _ -> Info
    | Split_term _ -> Info
    | Forbidden_interactive_command _ -> Error
    | Not_enough_to_undo -> Error
    | Commands_undone _ -> Info
    | Section_opened _ -> Info
    | Section_closed _ -> Info
    | Invalid_section_name _ -> Error
    | No_such_section -> Error
    | Display_set _ -> Info
    | Options_set _ -> Info
    | Break -> Error
    | Dependent _ -> Error
    | Fatalize _ -> Error
    | No_holes_allowed _ -> Error
    | Invalid_instant _ -> Bug
    | Wrong_dimension_of_field _ -> Error
    | Invalid_field_suffix _ -> Error
    | Oracle_failed _ -> Error
    | Extern _ -> Error
    | Invalid_flags -> Error
    | Typeless_meta _ -> Bug

  (** A short, concise, ideally Google-able string representation for each message code. *)
  let short_code : t -> string = function
    (* Usually bugs (at least, if they escape to the user) *)
    | Anomaly _ -> "E0000"
    | No_such_level _ -> "E0001"
    | Dependent _msg -> "E0002"
    | Invalid_degeneracy_action _ -> "E0003"
    | Self_used -> "E0004"
    | Evaluating_display_term _ -> "E0005"
    | Fatalize _msg -> "E0006"
    | Typeless_meta _ -> "E0007"
    (* Past and future features *)
    | Unimplemented _ -> "E0100"
    | Deprecated _ -> "E0101"
    (* Parse errors *)
    | Parse_error _ -> "E0200"
    | Parsing_ambiguity _ -> "E0201"
    | Invalid_variable _ -> "E0202"
    | Invalid_field _ -> "E0203"
    | Invalid_constr _ -> "E0204"
    | Invalid_numeral _ -> "E0205"
    | Invalid_degeneracy _ -> "E0206"
    | No_relative_precedence _ -> "E0207"
    | Unrecognized_attribute -> "E0208"
    | Display_only_syntax _ -> "E0209"
    | Generative_copy -> "W0210"
    | Comment_end_in_string -> "E0211"
    | Encoding_error -> "E0212"
    (* Scope errors *)
    | Unbound_variable _ -> "E0300"
    | Undefined_constant _ -> "E0301"
    | Undefined_metavariable _ -> "E0302"
    | Locked_variable -> "E0303"
    | Hidden_variable _ -> "E0304"
    (* Bidirectional typechecking and case trees *)
    | Nonsynthesizing _ -> "E0400"
    | Unequal_synthesized_type _ -> "E0401"
    | Synthesizing_recursion _ -> "E0402"
    | Bare_case_tree_construct _ -> "H0403"
    | Invalid_synthesized_type _ -> "E0404"
    | Type_expected _ -> "E0405"
    (* Dimensions *)
    | Dimension_mismatch _ -> "E0500"
    | Not_enough_lambdas _ -> "E0501"
    | Not_enough_arguments_to_function -> "E0502"
    | Not_enough_arguments_to_instantiation -> "E0503"
    | Type_not_fully_instantiated _ -> "E0504"
    | Instantiating_zero_dimensional_type _ -> "E0505"
    | Invalid_variable_face _ -> "E0506"
    | Not_enough_arguments_to_constructor -> "E0507"
    | Zero_dimensional_cube_abstraction _ -> "E0508"
    | Mismatched_dimensions_in_cube_abstraction _ -> "E0509"
    | Noncube_abstraction_in_higher_dimensional_match _ -> "E0510"
    | Invalid_higher_letonly _ -> "E0511"
    (* Degeneracies *)
    | Missing_argument_of_degeneracy _ -> "E0600"
    | Low_dimensional_argument_of_degeneracy _ -> "E0601"
    | Low_dimensional_type_of_degeneracy _ -> "E0602"
    (* Function-types and instantiations *)
    | Checking_lambda_at_nonfunction _ -> "E0700"
    | Applying_nonfunction_nontype _ -> "E0701"
    | Unexpected_implicitness _ -> "E0702"
    | Insufficient_dimension _ -> "E0703"
    | Unequal_synthesized_boundary _ -> "E0704"
    | Not_enough_domains _ -> "E0705"
    | Invalid_higher_function _ -> "E0706"
    | Invalid_nullary_application -> "E0707"
    | Expected_nullary_application -> "E0708"
    (* Record fields *)
    | No_such_field _ -> "E0800"
    | Wrong_dimension_of_field _ -> "E0801"
    | Invalid_field_suffix _ -> "E0802"
    (* Tuples *)
    | Checking_tuple_at_nonrecord _ -> "E0900"
    | Checking_tuple_at_degenerated_record _ -> "E0901"
    | Missing_field_in_tuple _ -> "E0902"
    | Extra_field_in_tuple _ -> "E0903"
    | Duplicate_field_in_tuple _ -> "E0904"
    | Invalid_field_in_tuple -> "E0905"
    | Tuple_pattern_at_nonrecord _ -> "E0906"
    | Missing_field_in_tuple_pattern _ -> "E0907"
    | Extra_field_in_tuple_pattern _ -> "E0908"
    (* Datatype constructors *)
    | No_such_constructor _ -> "E1000"
    | Wrong_number_of_arguments_to_constructor _ -> "E1001"
    | Missing_instantiation_constructor _ -> "E1002"
    | Unequal_indices _ -> "E1003"
    | Unequal_boundary_argument _ -> "E1004"
    | Wrong_dimension_of_constructor _ -> "E1005"
    (* Matches *)
    (* - Match variable *)
    | Unnamed_variable_in_match -> "E1100"
    | Matching_wont_refine _ -> "E1101"
    | Nonrefutable_modal_variable _ -> "E1102"
    | Split_wont_refine _ -> "E1103"
    (* E1104 is reserved for Match_parameter_depends_on_index in the "implicit" branch (#202). *)
    (* - Match type *)
    | Matching_on_nondatatype _ -> "E1105"
    | Matching_datatype_has_degeneracy _ -> "E1106"
    (* - Match branches *)
    | Missing_constructor_in_match _ -> "E1107"
    | No_such_constructor_in_match _ -> "E1108"
    | Duplicate_constructor_in_match _ -> "E1109"
    | Wrong_number_of_arguments_to_pattern _ -> "E1110"
    | Wrong_boundary_of_pattern_variable _ -> "E1111"
    | Duplicate_pattern_variable _ -> "E1112"
    | Wrong_number_of_patterns -> "E1113"
    | Inconsistent_patterns -> "E1114"
    | Overlapping_patterns -> "E1115"
    | No_remaining_patterns -> "E1116"
    | Invalid_refutation -> "E1117"
    | Matching_on_higher_datatype_in_hott_direction _ -> "E1119"
    | Higher_match_outside_case_tree _ -> "E1120"
    (* - Match motive *)
    | Wrong_number_of_arguments_to_motive _ -> "E1118"
    (* Comatches *)
    | Comatching_at_noncodata _ -> "E1400"
    | Comatching_at_degenerated_codata _ -> "E1401"
    | Missing_method_in_comatch _ -> "E1402"
    | Extra_method_in_comatch _ -> "E1403"
    | Duplicate_method_in_comatch _ -> "E1404"
    | Invalid_method_in_comatch -> "E1405"
    (* Canonical types *)
    | Universe_expected _ -> "E1500"
    | Duplicate_field_in_record _ -> "E1501"
    | Duplicate_method_in_codata _ -> "E1502"
    | Duplicate_constructor_in_data _ -> "E1503"
    | Wrong_boundary_of_record _ -> "E1504"
    | Invalid_constructor_type _ -> "E1505"
    | Missing_constructor_type _ -> "E1506"
    | Missing_higher_constructor_type _ -> "E1511"
    | Lower_and_higher_methods_in_codata _ -> "E1507"
    | Invalid_self_variable_type _ -> "E1508"
    | Higher_field_in_hott_direction _ -> "E1509"
    | Higher_constructor_in_hott_direction _ -> "E1510"
    (* Tactics *)
    | Choice_mismatch _ -> "E1600"
    | Calc_error _ -> "E1601"
    | No_implicit_goal_arg _ -> "E1602"
    (* Modal type theory *)
    | Mode_mismatch _ -> "E1700"
    | Modality_mismatch _ -> "E1701"
    | Modalcell_mismatch _ -> "E1702"
    | Non_mode_synthesizing _ -> "E1703"
    | Unknown_modality _ -> "E1704"
    | Overloaded_mode_mismatch _ -> "E1718"
    | Noncomposing_modality _ -> "E1719"
    | Missing_key _ -> "E1705"
    | Unknown_modalcell _ -> "E1706"
    | Key_mismatch _ -> "E1707"
    | Nonparametric_mode_degeneracy _ -> "E1708"
    | Intangible_modality _ -> "E1709"
    | Invalid_mode_theory _ -> "E1710"
    | Modality_not_sinister _ -> "E1711"
    | Wrong_locking_modality _ -> "E1712"
    | Modal_field_filtered_away _ -> "E1713"
    | Extra_filtered_field_in_tuple _ -> "E1714"
    | Nontransparent_window_modality _ -> "E1715"
    | Letonly_lock_mismatch _ -> "E1716"
    | Dot_for_existing_field _ -> "E1718"
    (* Commands *)
    | Too_many_commands -> "E2000"
    | Forbidden_interactive_command _ -> "E2001"
    | No_holes_allowed _ -> "E2002"
    | Invalid_instant _ -> "E2003"
    | Break -> "E2004"
    | Invalid_flags -> "E2005"
    (* def *)
    | Redefining_constant _ -> "E2100"
    | Redefining_theory_name _ -> "E2102"
    | Invalid_constant_name _ -> "E2101"
    (* notation *)
    | Invalid_tightness _ -> "E2200"
    | Invalid_notation_symbol _ -> "E2201"
    | Invalid_notation_pattern _ -> "E2202"
    | Fixity_mismatch -> "E2203"
    | Duplicate_notation_variable _ -> "E2204"
    | Invalid_notation_head _ -> "E2205"
    | Unused_notation_variable _ -> "E2206"
    | Notation_variable_used_twice _ -> "E2207"
    | Unbound_variable_in_notation _ -> "E2208"
    | Head_already_has_notation _ -> "E2209"
    | Invalid_notation_binder _ -> "E2211"
    (* import *)
    | Circular_import _ -> "E2300"
    | Library_has_extension _ -> "W2301"
    | Invalid_filename _ -> "E2302"
    | No_such_file _ -> "E2304"
    | Cant_write_compiled_file _ -> "W2305"
    | Library_modified _ -> "E2306"
    (* option *)
    | Invalid_option _ -> "E2320"
    | Conflicting_options _ -> "E2321"
    | Invalid_options _ -> "E2322"
    | Option_not_at_start -> "E2323"
    | Option_clause_conflict -> "E2324"
    | Discrete_direction _ -> "E2325"
    | Inherited_options _ -> "E2326"
    | Options_fixed_by_undone _ -> "E2327"
    | Flags_require_parametric _ -> "E2328"
    | Bootstrap_failed _ -> "E2329"
    (* chdir *)
    | Directory_changed _ -> "I2310"
    (* echo *)
    | Actions_in_compiled_file _ -> "W2400"
    (* undo *)
    | Not_enough_to_undo -> "E2500"
    (* section *)
    | No_such_section -> "E2600"
    | Invalid_section_name _ -> "E2601"
    (* errors of a client's own, each numbered by the client within this one code *)
    | Extern { code; _ } -> "E3100-" ^ code
    (* oracles *)
    | Oracle_failed _ -> "E3200"
    (* Interactive proof *)
    | Open_holes _ -> "W3000"
    | No_such_hole _ -> "E3001"
    | Open_holes_remaining _ -> "E3002"
    | Hole _ -> "I3003"
    | No_open_holes -> "I3004"
    | Invalid_split _ -> "I3005"
    (* Command progress and success *)
    | Constant_defined _ -> "I0000"
    | Constant_assumed _ -> "I0001"
    | Notation_defined _ -> "I0002"
    | Loading_file _ -> "I0003"
    | File_loaded _ -> "I0004"
    | Hole_solved _ -> "I0005"
    | Commands_undone _ -> "I0006"
    | Section_opened _ -> "I0007"
    | Section_closed _ -> "I0008"
    | Split_term _ -> "I0009"
    | Options_set _ -> "I0100"
    | Display_set _ -> "I0101"
    (* Control of execution *)
    | Quit _ -> "I0200"
    (* Debugging *)
    | Show _ -> "I9999"

  let debug_printing = true

  (* Describe a complete set of type theory options in the syntax of an "option" command.  The mode theory is always shown, even when it's the default trivial one. *)
  let show_options (opts : Options.t) =
    let paren_list xs = if xs = [] then "" else " (" ^ String.concat ", " xs ^ ")" in
    let parametric =
      List.map
        (fun (d : Options.direction) ->
          Printf.sprintf "parametric %c%s ≔ %d%s" d.letter (paren_list d.names) d.arity
            (if d.internal then "" else " (external)"))
        opts.directions in
    (* A discrete variant of a mode theory is selected by a "discrete" clause on its base theory. *)
    let letters cs = String.concat " " (List.map (String.make 1) cs) in
    let theory, discrete =
      match Option.bind (Theories.find opts.theory) (fun e -> e.discrete_of) with
      | Some base -> (base, [ Printf.sprintf "discrete ≔ %s" (letters opts.discrete) ])
      | None -> (opts.theory, []) in
    let names label xs = if xs = [] then [] else [ label ^ " ≔ " ^ String.concat " " xs ] in
    let clauses =
      discrete
      @ names "modes" opts.modes
      @ names "modalities" opts.modalities
      @ names "modalcells" opts.modalcells
      @ List.map
          (fun (m, t) ->
            Printf.sprintf "transparent %s ≔ %s" (Modality.string_of_gen_name m)
              (Modality.string_of_transparency t))
          opts.transparencies in
    String.concat ", "
      (parametric
      @ [ Printf.sprintf "modal ≔ %s%s" (Theories.to_string theory) (paren_list clauses) ])

  let rec default_text (err : t) : text =
    (* We notice printing errors that occur while formatting this message, and later report them as part of the message. *)
    let printing_errors = ref Emp in
    let msg =
      PrintingError.run ~env:(fun d -> printing_errors := Snoc (!printing_errors, d)) @@ fun () ->
      match err with
      | Dependent _ -> text "silent error: dependence on a previous error"
      | Fatalize _ -> text "silent error: fatalization"
      | Parse_error str -> textf "parse error: %s" str
      | Encoding_error -> text "UTF-8 encoding error"
      | Parsing_ambiguity strs ->
          textf
            "@[<hv 2>potential ambiguity (one notation is a prefix of another). Notations involved:@ %a@]"
            (pp_print_list ~pp_sep:pp_print_space pp_print_string)
            strs
      | Invalid_variable str -> textf "invalid local variable name: %s" (String.concat "." str)
      | Invalid_field str -> textf "invalid field name: %s" str
      | Invalid_constr str -> textf "invalid constructor name: %s" str
      | Invalid_numeral str -> textf "invalid numeral: %s" str
      | Invalid_degeneracy str ->
          if str = "" then text "missing degeneracy" else textf "invalid degeneracy: %s" str
      | Invalid_variable_face (k, fa) ->
          textf "invalid face: variable of dimension %s has no face '%s'" (string_of_dim0 k) fa
      | No_relative_precedence (n1, n2) ->
          textf
            "notations \"%s\" and \"%s\" have no relative precedence or associativity; they can only be combined with parentheses"
            n1 n2
      | Not_enough_lambdas n ->
          textf "not enough non-cube variables for higher-dimensional abstraction: need %d more" n
      | Zero_dimensional_cube_abstraction str ->
          textf "cube abstraction not allowed for zero-dimensional %s" str
      | Mismatched_dimensions_in_cube_abstraction (m, n) ->
          textf "can't combine cube abstractions of different dimensions: %s ≠ %s"
            (string_of_dim0 m) (string_of_dim0 n)
      | Noncube_abstraction_in_higher_dimensional_match n ->
          textf "%s-dimensional match requires cube abstraction" (string_of_dim0 n)
      | Not_enough_arguments_to_function ->
          text "not enough arguments for a higher-dimensional function application"
      | Not_enough_arguments_to_instantiation ->
          text "not enough arguments to instantiate a higher-dimensional type"
      | Not_enough_arguments_to_constructor ->
          text "not enough arguments to a higher-dimensional constructor application"
      | Type_not_fully_instantiated (str, n) ->
          textf "type not fully instantiated in %s (need %s more dimensions)" str
            (string_of_dim0 (D.pos n))
      | Instantiating_zero_dimensional_type ty ->
          textf "@[<hv 0>can't apply/instantiate a zero-dimensional type@;<1 2>%a@]" pp_printed
            (print ty)
      | Unequal_synthesized_type { got; expected; which; why } ->
          let str, p1, p2 = Unequal.printables why in
          textf
            "@[<hv 0>term synthesized type@;<1 2>%a@ but is being checked against type@;<1 2>%a@ unequal %s:@;<1 2>%a@ does not equal@;<1 2>%a%a@]"
            pp_printed (print got) pp_printed (print expected) str pp_printed (print p1) pp_printed
            (print p2)
            (pp_print_option
               ~none:(fun _ () -> ())
               (fun ppf which -> fprintf ppf "@ (hint: %s boundaries are explicit)" which))
            which
      | Unequal_synthesized_boundary { face; got; expected; why } ->
          let str, p1, p2 = Unequal.printables why in
          textf
            "@[<hv 0>the %s-boundary synthesized type@;<1 2>%a@ but is being checked against type@;<1 2>%a@ unequal %s:@;<1 2>%a@ does not equal@;<1 2>%a@]"
            (string_of_sface face) pp_printed (print got) pp_printed (print expected) str pp_printed
            (print p1) pp_printed (print p2)
      | Not_enough_domains dim ->
          textf "not enough domains for an %s-dimensional function type" (string_of_dim0 dim)
      | Invalid_higher_function str -> textf "invalid higher function-type: %s" str
      | Invalid_higher_letonly str -> textf "invalid higher-dimensional let-only: %s" str
      | Invalid_nullary_application -> text "invalid nullary application"
      | Expected_nullary_application -> text "expected nullary application"
      | Checking_tuple_at_degenerated_record r ->
          textf "can't check a tuple against a record %a with a nonidentity degeneracy applied"
            pp_printed (print r)
      | Comatching_at_degenerated_codata r ->
          textf "can't comatch against a codatatype %a with a nonidentity degeneracy applied"
            pp_printed (print r)
      | Missing_field_in_tuple (f, _) ->
          textf "record field '%s' missing in tuple" (Field.to_string f)
      | Missing_method_in_comatch (f, p) ->
          textf "codata method '%s%s' missing in comatch" (Field.to_string f)
            (Option.fold ~none:"" ~some:string_of_pbij p)
      | Extra_field_in_tuple f -> (
          match f with
          | Some f -> textf "field '%s' in tuple doesn't occur in record type" f
          | None -> text "too many un-labeled fields in tuple")
      | Extra_method_in_comatch (f, p) ->
          textf "method '%s' in comatch doesn't occur in codata type" (Field.strings_to_string f p)
      | Invalid_field_in_tuple -> text "invalid field in tuple"
      | Invalid_method_in_comatch -> text "invalid method in comatch"
      | Duplicate_field_in_tuple f -> textf "record field '%s' appears more than once in tuple" f
      | Tuple_pattern_at_nonrecord ty ->
          textf "@[<hv 0>matching tuple pattern against non-record type@;<1 2>%a@]" pp_printed
            (print ty)
      | Missing_field_in_tuple_pattern f -> textf "record field '%s' missing in tuple pattern" f
      | Extra_field_in_tuple_pattern f -> (
          match f with
          | Some f -> textf "field '%s' in tuple pattern doesn't occur in record type" f
          | None -> text "too many un-labeled fields in tuple pattern")
      | Duplicate_method_in_comatch (f, p) ->
          textf "method '%s' appears more than once in comatch" (Field.strings_to_string f p)
      | Missing_constructor_in_match c ->
          textf "missing match clause for constructor %s" (Constr.label_to_string c)
      | Unnamed_variable_in_match -> text "unnamed match variable"
      | Checking_lambda_at_nonfunction ty ->
          textf "@[<hv 0>checking abstraction against non-function type@;<1 2>%a@]" pp_printed
            (print ty)
      | Checking_tuple_at_nonrecord ty ->
          textf "@[<hv 0>checking tuple against non-record type@;<1 2>%a@]" pp_printed (print ty)
      | Choice_mismatch ty ->
          textf "@[<hv 0>multi-choice term doesn't match type@;<1 2>%a@]" pp_printed (print ty)
      | Calc_error e -> textf "error in calc: %a" pp_printed (print e)
      | No_implicit_goal_arg (fn, ty) ->
          textf "@[<hv 0>can't take an implicit argument for@;<1 2>%a@ from type@;<1 2>%a@]"
            pp_printed (print fn) pp_printed (print ty)
      | Comatching_at_noncodata ty ->
          textf "@[<hv 0>checking comatch against non-codata type@;<1 2>%a@]" pp_printed (print ty)
      | No_such_constructor (d, c) -> (
          match d with
          | `Data d ->
              textf "datatype %a has no constructor named %s" pp_printed (print d)
                (Constr.to_string c)
          | `Nondata d ->
              textf "non-datatype %a has no constructor named %s" pp_printed (print d)
                (Constr.to_string c)
          | `Other ty ->
              textf "@[<hv 0>non-datatype@;<1 2>%a@ has no constructor named %s@]" pp_printed
                (print ty) (Constr.to_string c))
      | Wrong_number_of_arguments_to_constructor (c, n) ->
          if n > 0 then
            textf "too many arguments to constructor %s (%d extra)" (Constr.to_string c) n
          else
            textf "not enough arguments to constructor %s (need %d more)" (Constr.to_string c)
              (abs n)
      | No_such_field (d, f) -> (
          let f =
            match f with
            | `Ins (f, p) -> Field.to_string f ^ string_of_ins p
            | `Pbij (f, p) -> Field.to_string f ^ string_of_pbij p
            | `Strings (str, ints) -> str ^ string_of_ins_ints ints
            | `Int n -> string_of_int n in
          match d with
          | `Record (eta, d) ->
              textf "%s type %a has no field named %s" (record_or_codata eta) pp_printed (print d) f
          | `Nonrecord d ->
              textf "non-record/codata type %a has no field named %s" pp_printed (print d) f
          | `Other tm -> textf "term %a has no field named %s" pp_printed (print tm) f
          | `Type tm ->
              textf "type %a has no field named %s (maybe turn off -parametric?)" pp_printed
                (print tm) f
          | `Degenerated_record eta ->
              let rc = record_or_codata eta in
              textf
                "%s type with a nonidentity degeneracy applied is no longer a %s, hence has no field named %s"
                rc rc f)
      | Wrong_dimension_of_field (eta, d, fld, used_at, intrinsic, err) ->
          let fldname =
            match fld with
            | `Field f -> Field.to_string f
            | `String s -> s in
          let err =
            match err with
            | `Ins p -> string_of_ins p
            | `Pbij p -> string_of_pbij p
            | `Ints ints -> string_of_ins_ints ints in
          let err = if err = "" then "empty suffix" else "suffix " ^ err in
          textf
            "@[<hv 0>field %s of %s type@;<1 2>%a@ has intrinsic dimension %s and used at dimension %s, can't have %s@]"
            fldname (record_or_codata eta) pp_printed (print d) (string_of_dim0 intrinsic)
            (string_of_dim0 used_at) err
      | Invalid_field_suffix (ty, f, p, evaldim) ->
          textf "invalid suffix %s for field %s of %s-dimensional type %a" (string_of_ins_ints p) f
            (string_of_dim0 evaldim) pp_printed (print ty)
      | Wrong_dimension_of_constructor { label = c, suffix; data; intrinsic; used_at } ->
          textf
            "@[<hv 0>constructor %s of datatype@;<1 2>%a@ has intrinsic dimension %s and used at dimension %s, can't have %s@]"
            (Constr.to_string c) pp_printed (print data) (string_of_dim0 intrinsic)
            (string_of_dim0 used_at)
            (match suffix with
            | [] -> "empty suffix"
            | _ -> "suffix " ^ Constr.suffix_to_string suffix)
      | Missing_instantiation_constructor (exp, got) ->
          let pp_got =
            match got with
            | `Nonconstr tm -> print tm
            | `Constr c -> print (PConstr c) in
          fun ppf ->
            fprintf ppf
              "@[<hv 0>instantiation arguments of datatype must be matching constructors:@ expected@;<1 2>%s@ but got@;<1 2>"
              (Constr.label_to_string exp);
            pp_printed ppf pp_got;
            pp_close_box ppf ()
      | Unequal_indices (t1, t2, why) ->
          let str, p1, p2 = Unequal.printables why in
          textf
            "@[<hv 0>index@;<1 2>%a@ of constructor application doesn't match the corresponding index@;<1 2>%a@ of datatype instance: unequal %s:@;<1 2>%a@ does not equal@;<1 2>%a@]"
            pp_printed (print t1) pp_printed (print t2) str pp_printed (print p1) pp_printed
            (print p2)
      | Unequal_boundary_argument { face; got; expected; why } ->
          let str, p1, p2 = Unequal.printables why in
          textf
            "@[<hv 0>supplied %s-boundary argument@;<1 2>%a@ doesn't match the one determined by the type@;<1 2>%a@ unequal %s:@;<1 2>%a@ does not equal@;<1 2>%a@]"
            (string_of_sface face) pp_printed (print got) pp_printed (print expected) str pp_printed
            (print p1) pp_printed (print p2)
      | Unbound_variable (c, alt) -> (
          match alt with
          | [] -> textf "unbound variable: %s" c
          (* | [ (parts, fields) ] ->
                   textf "unbound variable: %s (hint: did you mean %s .%s ?)" c (String.concat "." parts)
                     (String.concat " ." fields) *)
          | _ ->
              textf "@[<v 0>unbound variable: %s (hint: did you mean one of:@;<1 2>%a@ ?)@]" c
                (pp_print_list
                   ~pp_sep:(fun ppf () -> pp_print_break ppf 1 2)
                   (fun ppf (p, f) ->
                     pp_print_string ppf (String.concat "." p);
                     pp_print_string ppf " .";
                     pp_print_list
                       ~pp_sep:(fun ppf () -> pp_print_string ppf " .")
                       pp_print_string ppf f))
                alt)
      (* The difference between "unbound variable" and "undefined constant" is that "undefined constant" is a BUG: it means a constant name was found in Scope, but its definition is missing from Global.  "Unbound variable" is the user error of writing a name that's NEITHER a local variable nor a constant in scope. *)
      | Undefined_constant c -> textf "undefined constant: %a" pp_printed (print c)
      | Undefined_metavariable v -> textf "undefined metavariable: %a" pp_printed (print v)
      | Nonsynthesizing pos -> textf "non-synthesizing term in synthesizing position (%s)" pos
      | Low_dimensional_argument_of_degeneracy { name; needed; got } ->
          textf "@[<hv 0>insufficient dimension for argument of degeneracy '%s':@  %a@]" name
            (pp_needed_dim got) needed
      | Low_dimensional_type_of_degeneracy { name; needed; got } ->
          textf "@[<hv 0>insufficient dimension for expected type of degeneracy '%s':@  %a@]" name
            (pp_needed_dim got) needed
      | Missing_argument_of_degeneracy (`None, deg) ->
          textf "missing argument for degeneracy %s" deg
      | Missing_argument_of_degeneracy (`Placeholder, deg) ->
          textf "argument of degeneracy %s can't be omitted: it can't be determined from the type"
            deg
      | Applying_nonfunction_nontype (tm, ty) ->
          textf
            "@[<hv 0>attempt to apply/instantiate@;<1 2>%a@ of type@;<1 2>%a@ which is not a function-type or universe@]"
            pp_printed (print tm) pp_printed (print ty)
      | Unexpected_implicitness (i, what, str) ->
          textf "unexpected %s %s: %s"
            (match i with
            | `Implicit -> "implicit"
            | `Explicit -> "explicit")
            what str
      | Insufficient_dimension { needed; got; which } ->
          textf
            "@[<hv 0>insufficient dimension of primary argument for %s:@ %s does not factor through %s@]"
            which (string_of_dim0 got) (string_of_dim0 needed)
      | Unimplemented str -> textf "unimplemented: %s" str
      | Deprecated str -> textf "deprecated: %s" str
      | Matching_datatype_has_degeneracy ty ->
          textf
            "@[<hv 0>can't match on element of datatype@;<1 2>%a@ that has a degeneracy applied@]"
            pp_printed (print ty)
      | Wrong_number_of_arguments_to_pattern (c, n) ->
          if n > 0 then
            textf "too many arguments to constructor %s in match pattern (%d extra)"
              (Constr.to_string c) n
          else
            textf "not enough arguments to constructor %s in match pattern (need %d more)"
              (Constr.to_string c) (abs n)
      | Wrong_boundary_of_pattern_variable n ->
          if n > 0 then
            textf "too many boundary arguments for higher-dimensional pattern variable (%d extra)" n
          else
            textf
              "not enough boundary arguments for higher-dimensional pattern variable (need %d more)"
              (abs n)
      | Wrong_number_of_arguments_to_motive n ->
          textf "wrong number of arguments for match motive: should be %d" n
      | No_such_constructor_in_match (d, c) ->
          textf "datatype %a being matched against has no constructor %s" pp_printed (print d)
            (Constr.label_to_string c)
      | Duplicate_constructor_in_match c ->
          textf "constructor %s appears twice in match" (Constr.label_to_string c)
      | Matching_on_nondatatype ty ->
          textf "@[<hv 0>can't match on variable belonging to non-datatype@;<1 2>%a@]" pp_printed
            (print ty)
      | Matching_wont_refine (msg, Some d) ->
          textf "@[<hv 0>match will not refine the goal or context (%s):@;<1 2>%a@]" msg pp_printed
            (print d)
      | Matching_wont_refine (msg, None) ->
          textf "match will not refine the goal or context (%s)" msg
      | Split_wont_refine msg ->
          textf
            "@[<hv 0>match will not refine the goal or context (%s);@ to bind the pattern variables to the fields of the discriminee, use 'let' instead@]"
            msg
      | Dimension_mismatch (op, a, b) ->
          textf "dimension mismatch in %s (%s ≠ %s)" op (string_of_dim0 a) (string_of_dim0 b)
      | Mode_mismatch (_, op, a, why, b) ->
          let why =
            match why with
            | None -> ""
            | Some (`Tgt s) -> " (target of " ^ s ^ ")"
            | Some (`Src s) -> " (source of " ^ s ^ ")"
            | Some (`Htgt s) -> " (horizontal target of " ^ s ^ ")"
            | Some (`Hsrc s) -> " (horizontal source of " ^ s ^ ")" in
          textf "mode mismatch in %s (%s%s ≠ %s)" op (Mode.name a) why (Mode.name b)
      | Modality_mismatch (_, op, a, b) ->
          textf "modality mismatch in %s (%a ≠ %a)" op pp_printed
            (print (PString (Modality.to_string a)))
            pp_printed
            (print (PString (Modality.to_string b)))
      | Modalcell_mismatch (op, a, b) ->
          textf "modal cell mismatch in %s (%s ≠ %s)" op (Modalcell.to_string a)
            (Modalcell.to_string b)
      | Non_mode_synthesizing str -> textf "cannot synthesize a mode: %s" str
      | Invalid_mode_theory str -> textf "invalid mode theory: %s" str
      | Nonparametric_mode_degeneracy (name, mode) ->
          textf "degeneracy %s is not allowed at mode %s, which is nonparametric" name
            (Mode.name mode)
      | Unknown_modality c -> textf "unknown modality %s" c
      | Overloaded_mode_mismatch (op, name, which, modes, b) ->
          let which =
            match which with
            | `Tgt -> "target"
            | `Src -> "source" in
          textf "mode mismatch in %s (no modality %s has %s %s; theirs are %s)" op name which
            (Mode.name b)
            (String.concat ", " (List.map (fun (Mode.Wrap a) -> Mode.name a) modes))
      | Noncomposing_modality c -> textf "generators of modality %s don't compose" c
      | Unknown_modalcell c -> textf "unknown modal cell %s" c
      | Key_mismatch (name, [ Wrap key ], ctx_lock) ->
          textf "vertical target %s of key %s doesn't match any suffix of context locks %s"
            (Modality.to_string (Modalcell.vtgt key))
            (String.concat "." name) (Modality.to_string ctx_lock)
      | Key_mismatch (name, keys, ctx_lock) ->
          textf
            "none of the vertical targets %s of the keys named %s matches a suffix of context locks %s"
            (String.concat ", "
               (List.map
                  (fun (Modalcell.Wrap key : _ Modalcell.cod2_wrapped) ->
                    Modality.to_string (Modalcell.vtgt key))
                  keys))
            (String.concat "." name) (Modality.to_string ctx_lock)
      | Letonly_lock_mismatch (lock, ctx_lock) ->
          textf "let-only lock %s doesn't match any suffix of context locks %s"
            (Modality.to_string lock) (Modality.to_string ctx_lock)
      | Intangible_modality m -> textf "modality %s is not tangible" (Modality.to_string m)
      | Nontransparent_window_modality (m, t, _, `Recursive) ->
          textf
            "window modality %s has transparency '%s', but a datatype with indirectly recursive constructors requires at least 'any'"
            (Modality.to_string m)
            (Modality.string_of_transparency t)
      | Nontransparent_window_modality (m, t, _, `Direct) ->
          textf
            "window modality %s has transparency '%s', but a datatype with recursive constructors requires at least 'finitary'"
            (Modality.to_string m)
            (Modality.string_of_transparency t)
      | Nontransparent_window_modality (m, t, _, `Unknown) ->
          textf
            "window modality %s has transparency '%s', but a datatype that might have recursive constructors requires at least 'any'"
            (Modality.to_string m)
            (Modality.string_of_transparency t)
      | Nontransparent_window_modality (m, t, false, `Nonrecursive) ->
          textf
            "window modality %s has transparency '%s', but a datatype with more than one constructor requires at least 'nonrecursive'"
            (Modality.to_string m)
            (Modality.string_of_transparency t)
      | Nontransparent_window_modality (m, t, true, `Nonrecursive) ->
          textf
            "window modality %s has transparency '%s', but matching against a datatype requires at least 'singleton'"
            (Modality.to_string m)
            (Modality.string_of_transparency t)
      | Nonrefutable_modal_variable m ->
          textf
            "refutation window modality %s has transparency '%s', but at least 'nonrecursive' is required"
            (Modality.to_string m)
            (Modality.string_of_transparency (Modality.transparency m))
      | Missing_key (vdom, vcod) ->
          textf "use of %a variable behind %a lock requires a key" pp_printed
            (print (PString (Modality.to_string vdom)))
            pp_printed
            (print (PString (Modality.to_string vcod)))
      | Modality_not_sinister m ->
          textf "modal field annotation %s is not sinister" (Modality.to_string m)
      | Wrong_locking_modality { field; expected; got } -> (
          match (expected, got) with
          | Some expected, Some got ->
              textf
                "field %s is modal with left adjoint %s, but was projected with locking modality %s"
                field (Modality.to_string expected) (Modality.to_string got)
          | Some expected, None ->
              textf
                "field %s is modal with left adjoint %s, so projecting it from a term other than a variable or constant requires a locking annotation such as (_ : %s | _) .%s"
                field (Modality.to_string expected) (Modality.to_string expected) field
          | None, Some got ->
              textf "field %s is not modal, but was projected with locking modality %s" field
                (Modality.to_string got)
          | None, None -> textf "field %s has mismatched locking modalities" field)
      | Modal_field_filtered_away (field, m) ->
          textf "field %s does not exist at this dimension: its modality %s is discrete there" field
            (Modality.to_string m)
      | Extra_filtered_field_in_tuple (`Labeled, field, m) ->
          textf
            "field %s must be omitted or given as '.' at this dimension: its modality %s is discrete there"
            (Field.to_string field) (Modality.to_string m)
      | Extra_filtered_field_in_tuple (`Unlabeled, field, m) ->
          textf
            "unlabeled component assigned to field %s, which doesn't exist at this dimension since its modality %s is discrete there: write '.' in its place, or label the following components"
            (Field.to_string field) (Modality.to_string m)
      | Dot_for_existing_field field ->
          textf "'.' given for field %s, which is not modally filtered away at this dimension" field
      | Anomaly str -> textf "anomaly: %s" str
      | Self_used -> text "uncaught use of self-variable in a field-variable record display"
      | No_such_level i -> textf "@[<hov 2>no level variable@ %a@ in context@]" pp_printed (print i)
      | Redefining_constant name ->
          textf "redefining constant: %a" pp_printed (print (PString (String.concat "." name)))
      | Redefining_theory_name name ->
          textf "can't redefine %a,@ which belongs to the type theory" pp_printed
            (print (PString (String.concat "." name)))
      | Invalid_constant_name (name, why) ->
          textf "invalid constant name: %a%a" pp_printed
            (print (PString (String.concat "." name)))
            (pp_print_option ~none:(fun _ _ -> ()) (fun ppf -> fprintf ppf " (%s)"))
            why
      | Too_many_commands -> text "too many commands: enter one at a time"
      | Fixity_mismatch ->
          text
            "notation command doesn't match pattern (tightness must be omitted only for outfix notations)"
      | Invalid_notation_pattern str -> textf "invalid notation pattern: %s" str
      | Invalid_tightness str -> textf "invalid tightness: %s" str
      | Invalid_notation_symbol str -> textf "invalid notation symbol: %s" str
      | Invalid_notation_head str -> textf "invalid notation head: %s" str
      | Duplicate_notation_variable x -> textf "duplicate notation variable: '%s'" x
      | Unused_notation_variable x -> textf "unused notation variable: '%s'" x
      | Notation_variable_used_twice x -> textf "notation variable '%s' used twice" x
      | Unbound_variable_in_notation xs ->
          textf "unbound variable(s) in notation definition: %s" (String.concat ", " xs)
      | Invalid_notation_binder err -> (
          let show_modality = function
            | [] -> "no modality"
            | m -> "modality " ^ String.concat " " m in
          match err with
          | `Typed_var_not_bound x ->
              textf
                "invalid binding in notation: variable '%s' of a typed binder must be bound by an abstraction"
                x
          | `Typed_type_bound ty ->
              textf
                "invalid binding in notation: type '%s' of a typed binder can't be bound by an abstraction"
                ty
          | `Too_few_arguments head ->
              textf
                "invalid binding in notation: %a doesn't take enough arguments for this notation"
                pp_printed (print head)
          | `Arg_arity (xs, body, head, k, found) ->
              textf
                "invalid binding in notation: argument (%s ↦ %s) of %a must have a function-type@ with at least %d argument%s,@ but its type %s"
                (String.concat " " xs) body pp_printed (print head) k
                (if k = 1 then "" else "s")
                (match found with
                | `Only 0 -> "is not a function-type"
                | `Only n -> Printf.sprintf "has only %d" n
                | `Higher -> "has a higher-dimensional argument")
          | `Higher_abstraction (xs, body, head) ->
              textf
                "invalid binding in notation: argument (%s ↦ %s) of %a can't be an abstraction,@ since it is higher-dimensional and its boundary can't be inferred"
                (String.concat " " xs) body pp_printed (print head)
          | `Placeholder_modality (x, head, arg_modality) ->
              textf
                "invalid binding in notation: typed binder %s can't have a placeholder modality,@ since the type of %a binds it with %s"
                x pp_printed (print head) (show_modality arg_modality)
          | `Named_modality (x, modality, head) ->
              textf
                "invalid binding in notation: typed binder %s can't have a specific %s,@ since that isn't determined by the head %a;@ use a placeholder (%s :_| …) to allow any modality"
                x (show_modality modality) pp_printed (print head) x
          | `Arg_modality (x, binder_modality, xs, body, head, arg_modality) ->
              textf
                "invalid binding in notation: typed binder %s has %s,@ but the type of argument (%s ↦ %s) of %a binds it with %s"
                x (show_modality binder_modality) (String.concat " " xs) body pp_printed
                (print head) (show_modality arg_modality))
      | Head_already_has_notation name ->
          textf "replacing printing notation for %s (previous notation will still be parseable)"
            name
      | Constant_assumed { name; holes } ->
          if holes > 1 then
            textf "axiom %a assumed, containing %d holes" pp_printed (print name) holes
          else if holes = 1 then textf "axiom %a assumed, containing 1 hole" pp_printed (print name)
          else textf "axiom %a assumed" pp_printed (print name)
      | Constant_defined { names; holes } -> (
          match names with
          | [] -> textf "anomaly: no constant defined"
          | [ name ] ->
              if holes > 1 then
                textf "constant %a defined, containing %d holes" pp_printed (print name) holes
              else if holes = 1 then
                textf "constant %a defined, containing 1 hole" pp_printed (print name)
              else textf "constant %a defined" pp_printed (print name)
          | _ ->
              (if holes > 1 then
                 textf "@[<v 2>constants defined mutually, containing %d holes:@,%a@]" holes
               else if holes = 1 then
                 textf "@[<v 2>constants defined mutually, containing 1 hole:@,%a@]"
               else textf "@[<v 2>constants defined mutually:@,%a@]")
                (fun ppf names -> pp_print_list (fun ppf name -> pp_printed ppf name) ppf names)
                (List.map (fun name -> print name) names))
      | Notation_defined name -> textf "notation %s defined" name
      | Evaluating_display_term str -> textf "evaluating display-only %s" str
      | Show (str, x) -> textf "%s: %a" str pp_printed (print x)
      | Comment_end_in_string ->
          text "comment-end sequence `} in quoted string: cannot be commented out"
      | Universe_expected (`Check, str, ty) ->
          textf "checking %s at non-universe %a" str pp_printed (print ty)
      | Universe_expected (`Synth, str, ty) ->
          textf "synthesizing %s gave non-universe %a" str pp_printed (print ty)
      | Bare_case_tree_construct str ->
          textf "%s encountered outside case tree, wrapping in implicit let-binding" str
      | Duplicate_method_in_codata fld ->
          textf "duplicate method in codatatype: %s" (Field.to_string fld)
      | Lower_and_higher_methods_in_codata fld ->
          textf "codatatype has both lower and higher methods named '%s'" fld
      | Duplicate_field_in_record fld ->
          textf "duplicate field in record type: %s" (Field.to_string fld)
      | Duplicate_constructor_in_data c ->
          textf "duplicate constructor in datatype: %s" (Constr.to_string c)
      | Wrong_boundary_of_record n ->
          if n > 0 then
            textf "too many variables in boundary of higher-dimensional record (%d extra)" n
          else
            textf "not enough variables in boundary of higher-dimensional record (need %d more)"
              (abs n)
      | Invalid_constructor_type (c, why) -> (
          match why with
          | Left str -> textf "invalid output type for constructor %s:@ %s" (Constr.to_string c) str
          | Right why ->
              let str, p1, p2 = Unequal.printables why in
              textf
                "invalid output type for constructor %s:@ unequal %s:@;<1 2>%a@ does not equal@;<1 2>%a"
                (Constr.to_string c) str pp_printed (print p1) pp_printed (print p2))
      | Invalid_self_variable_type (f, why) -> (
          match why with
          | Left str -> textf "invalid self variable type for field %s:@ %s" (Field.to_string f) str
          | Right why ->
              let str, p1, p2 = Unequal.printables why in
              textf
                "invalid self variable type for field %s:@ unequal %s:@;<1 2>%a@ does not equal@;<1 2>%a"
                (Field.to_string f) str pp_printed (print p1) pp_printed (print p2))
      | Higher_constructor_in_hott_direction (c, i) ->
          textf "higher constructor %s.%s. may not involve the HOTT direction %c"
            (Constr.to_string c) (string_of_dim i) (Dir.letter Dir.hott)
      | Higher_match_outside_case_tree d ->
          textf
            "datatype %a has higher constructors, so a match against it that isn't a variable match can't be part of a case tree; wrapping it in an auxiliary function"
            pp_printed (print d)
      | Matching_on_higher_datatype_in_hott_direction (d, n) ->
          textf
            "datatype %a has higher constructors, so its %s-dimensional version can't be matched against, since that involves the HOTT direction %c"
            pp_printed (print d) (string_of_dim n) (Dir.letter Dir.hott)
      | Higher_field_in_hott_direction f ->
          textf "higher field %s.%s may not involve the HOTT direction %c" (Field.to_string f)
            (string_of_dim (Field.dim f))
            (Dir.letter Dir.hott)
      | Missing_higher_constructor_type (c, i) ->
          textf "missing type for higher constructor %s.%s." (Constr.to_string c) (string_of_dim i)
      | Missing_constructor_type c ->
          textf "missing type for constructor %s of indexed datatype" (Constr.to_string c)
      | Locked_variable -> text "variable not available inside external degeneracy"
      | Hidden_variable `Key -> text "variable hidden by key application"
      | Hidden_variable `Lock -> text "variable hidden by lock"
      | Hole (n, ty) -> textf "@[<v 0>hole %s:@,%a@]" n pp_printed (print ty)
      | No_open_holes -> text "no open holes"
      | Open_holes n ->
          if n = 1 then text "there is 1 open hole" else textf "there are %d open holes" n
      | Open_holes_remaining src -> (
          match src with
          | `File name -> textf "file %s contains open holes" name
          | `Stdin -> textf "stdin contains open holes"
          | `String -> textf "command-line exec string contains open holes")
      | Quit (Some src) -> textf "execution of %s terminated by quit" src
      | Quit None -> text "execution terminated by quit"
      | Synthesizing_recursion c ->
          textf "for '%a' to be recursive, it must have a declared type" pp_printed (print c)
      | Invalid_synthesized_type (str, ty) ->
          textf "type %a synthesized by %s is invalid for entire term" pp_printed (print ty) str
      | Unrecognized_attribute -> textf "unrecognized attribute"
      | Display_only_syntax str -> textf "display-only syntax can't be parsed: %s" str
      | Generative_copy ->
          textf "a term copied from a printed local case tree won't be equal to the original"
      | Invalid_degeneracy_action (str, nk, n) ->
          textf
            "invalid degeneracy action on %s: dimension '%s' doesn't factor through codomain '%s'"
            str (string_of_dim0 nk) (string_of_dim0 n)
      | Wrong_number_of_patterns -> text "wrong number of patterns for match"
      | Inconsistent_patterns -> text "inconsistent patterns in match"
      | Overlapping_patterns -> text "overlapping patterns in match"
      | No_remaining_patterns -> text "no remaining patterns while parsing match"
      | Invalid_refutation -> text "invalid refutation: no discriminee has an empty type"
      | Duplicate_pattern_variable x ->
          textf "variable name '%s' used more than once in match patterns" x
      | Type_expected (str, got) ->
          textf "expected type while %s, got %a" str pp_printed (print got)
      | Circular_import files ->
          textf "circular imports:@,@[<v 2>%a@]"
            (pp_print_list
               ~pp_sep:(fun ppf () ->
                 pp_print_cut ppf ();
                 pp_print_string ppf "imports ")
               pp_print_string)
            files
      | Loading_file file -> textf "loading file: %s" file
      | File_loaded (file, `Compiled) -> textf "file loaded: %s (compiled)" file
      | File_loaded (file, `Source) -> textf "file loaded: %s (source)" file
      | Library_has_extension file -> textf "putative library name '%s' has extension" file
      | Invalid_filename file -> textf "filename '%s' does not have 'ny' extension" file
      | Library_modified file ->
          textf "library '%s' was already loaded this session but has been modified since then" file
      | Directory_changed dir -> textf "current directory changed to@ %s" dir
      | No_such_file file -> textf "error opening file: %s" file
      | Cant_write_compiled_file file -> textf "can't write compiled file: %s" file
      | Actions_in_compiled_file file ->
          textf "not re-executing echo/synth/show commands when loading compiled file %s" file
      | Invalid_option (what, msg) -> textf "invalid 'option %s':@ %s" what msg
      | Conflicting_options (src1, src2, diffs) ->
          textf "conflicting type theory options between %s and %s:@ %s" src1 src2
            (String.concat ", " diffs)
      | Invalid_options msgs -> textf "invalid type theory options:@ %s" (String.concat ", " msgs)
      | Inherited_options src ->
          textf
            "deprecated: %s inherits a parametric or modal type theory:@ give it an 'option' command"
            src
      | Option_not_at_start -> textf "'option' must precede any other command and be unique"
      | Options_fixed_by_undone diffs ->
          textf
            "the type theory was fixed by commands that have since been undone or that failed,@ and can only be changed by restarting Narya:@ %s"
            (String.concat ", " diffs)
      | Option_clause_conflict -> textf "'option' clause conflict"
      | Discrete_direction (named, `Hott) ->
          textf
            "'discrete' clause names direction %c, which is that of higher observational type theory and can't be discrete"
            named
      | Discrete_direction (named, `Undeclared) ->
          textf "'discrete' clause names direction %c, but there is no 'parametric' setting for it"
            named
      | Flags_require_parametric [] ->
          text "-parametric requires -direction, to name the direction of parametricity it adds"
      | Flags_require_parametric flags ->
          textf "%s require%s -parametric" (String.concat ", " flags)
            (if List.length flags = 1 then "s" else "")
      | Bootstrap_failed output ->
          textf "failed to bootstrap the fibrancy of the type theory:@ %s" (String.trim output)
      | No_such_hole i -> textf "no open hole numbered %d" i
      | Invalid_split (which, str) ->
          textf "invalid split: %s belongs to a %s"
            (match which with
            | `Goal -> "goal"
            | `Term -> "term")
            str
      | Hole_solved h ->
          if h > 1 then textf "hole solved, containing %d new holes" h
          else if h = 1 then text "hole solved, containing 1 new hole"
          else text "hole solved"
      | Split_term t -> textf "@[<v 2>split successful, hole could be solved by:@;%a@]" pp_printed t
      | Forbidden_interactive_command cmd ->
          textf "command '%s' only allowed in interactive mode" cmd
      | Not_enough_to_undo -> text "not enough commands to undo"
      | Commands_undone n -> if n = 1 then text "1 command undone" else textf "%d commands undone" n
      | Section_opened prefix -> textf "section %s opened" (String.concat "." prefix)
      | Section_closed prefix -> textf "section %s closed" (String.concat "." prefix)
      | Display_set (setting, str) -> textf "display set %s to %s" setting str
      | Options_set opts -> textf "options set: %s" (show_options opts)
      | No_such_section -> text "no section here to end"
      | Invalid_section_name name -> textf "invalid section name: %s" (String.concat "." name)
      | Break -> text "user interrupt"
      | No_holes_allowed str -> (
          match str with
          | `Command cmd -> textf "command '%s' cannot contain holes" cmd
          | `File file -> textf "imported file '%s' cannot contain holes" file
          | `Other where -> textf "%s cannot contain holes" where)
      | Invalid_instant instant -> textf "invalid instant: %s" instant
      | Oracle_failed _ -> text "oracle failed"
      | Extern { text = t; _ } -> text t
      | Invalid_flags -> text "invalid combination of command-line flags"
      | Typeless_meta (m, why) ->
          textf "typeless meta in %s: %a"
            (match why with
            | `Let -> "let-binding"
            | `Bare -> "bare case tree")
            pp_printed (print (PMeta m)) in
    match !printing_errors with
    | Emp -> msg
    | Snoc _ ->
        if debug_printing then
          textf
            "@[<v 0>%t@;@;displaying this error encountered one or more terms that are unprintable; errors encountered were:@;%a@]"
            msg
            (pp_print_list (fun ppf x -> default_text x ppf))
            (Bwd.to_list !printing_errors)
        else
          textf
            "@[<v 0>%t@;@;(displaying this error encountered one or more terms that are unprintable,@ probably due to previous errors.@ If there are no other errors, this is probably a bug; please report it.)@]"
            msg
end

module Delegate = Asai.StructuredReporter.Make (Code)
include Delegate

let ( <|> ) : type a. a option -> Code.t -> a =
 fun x e ->
  match x with
  | Some x -> x
  | None -> fatal e

(* Re-raise one diagnostic, if given, otherwise another. *)
let fatal_or d e =
  match d with
  | Some d -> fatal_diagnostic d
  | None -> fatal e

(* Don't try to set the 'message' field of an Asai.Diagnostic.t directly, since the 'explanation' field was already computed from it.  Use this function instead.  See https://github.com/RedPRL/asai/issues/189. *)
let with_message d message =
  let explanation = Asai.Range.locate_opt d.explanation.loc (Code.default_text message) in
  { d with message; explanation }

(* Whether a diagnostic is a bug. *)
let is_bug (d : Code.t Asai.Diagnostic.t) = d.severity = Bug

(* Smart constructors *)

let struct_at_degenerated_type : type s et. (s, et) eta -> printable -> Code.t =
 fun eta name ->
  match eta with
  | Eta -> Checking_tuple_at_degenerated_record name
  | Noeta -> Comatching_at_degenerated_codata name

let extra_field_in_struct : type s et. (s, et) eta -> string * string list -> Code.t =
 fun eta fld ->
  match eta with
  | Eta -> Extra_field_in_tuple (Some (fst fld))
  | Noeta -> Extra_method_in_comatch fld

let duplicate_field_in_type : type s et i. (s, et) eta -> i Field.t -> Code.t =
 fun eta fld ->
  match eta with
  | Eta -> Duplicate_field_in_record fld
  | Noeta -> Duplicate_method_in_codata fld

let duplicate_field_in_struct : type s et. (s, et) eta -> string * string list -> Code.t =
 fun eta fld ->
  match eta with
  | Eta -> Duplicate_field_in_tuple (fst fld)
  | Noeta -> Duplicate_method_in_comatch (fst fld, snd fld)

let missing_field_in_struct : type s et i n r.
    (s, et) eta -> ?pbij:(n, s, i, r) pbij -> i Field.t -> Code.t =
 fun eta ?pbij fld ->
  match eta with
  | Eta -> Missing_field_in_tuple (fld, pbij)
  | Noeta -> Missing_method_in_comatch (fld, pbij)

let struct_at_nonrecord : type s et. (s, et) eta -> printable -> Code.t =
 fun eta p ->
  match eta with
  | Eta -> Checking_tuple_at_nonrecord p
  | Noeta -> Comatching_at_noncodata p

type dim_err = { make : 'a 'b. needed:'a D.t -> got:'b D.t -> Code.t }

let low_dim_arg_err (name : string) : dim_err =
  {
    make =
      (fun ~needed ~got ->
        Low_dimensional_argument_of_degeneracy { name; needed = Needed_dim needed; got });
  }

let low_dim_ty_err (name : string) : dim_err =
  {
    make =
      (fun ~needed ~got ->
        Low_dimensional_type_of_degeneracy { name; needed = Needed_dim needed; got });
  }

let anomaly_dim_err str : dim_err =
  {
    make =
      (fun ~needed ~got ->
        let _ = (needed, got) in
        Anomaly str);
  }

(* A name that is not found, or whose generators (of which there may be several with the same name) all have the wrong target or source. *)
type modality_error =
  [ `Not_found of string Asai.Range.located
  | `Wrong_tgt of Mode.wrapped list * string Asai.Range.located * Mode.wrapped
  | `Wrong_src of Mode.wrapped list * string Asai.Range.located * Mode.wrapped ]

let modality_fatal : type a. string -> modality_error -> a =
 fun str -> function
  | `Not_found m -> fatal ?loc:m.loc (Unknown_modality m.value)
  | `Wrong_tgt ([ Wrap a ], m, Wrap b) ->
      fatal ?loc:m.loc ~severity:Asai.Diagnostic.Error
        (Mode_mismatch (`User, str, a, Some (`Tgt m.value), b))
  | `Wrong_src ([ Wrap a ], m, Wrap b) ->
      fatal ?loc:m.loc ~severity:Asai.Diagnostic.Error
        (Mode_mismatch (`User, str, a, Some (`Src m.value), b))
  | `Wrong_tgt (modes, m, Wrap b) ->
      fatal ?loc:m.loc ~severity:Asai.Diagnostic.Error
        (Overloaded_mode_mismatch (str, m.value, `Tgt, modes, b))
  | `Wrong_src (modes, m, Wrap b) ->
      fatal ?loc:m.loc ~severity:Asai.Diagnostic.Error
        (Overloaded_mode_mismatch (str, m.value, `Src, modes, b))

let modalcell_fatal : type a. string -> modality_error -> a =
 fun str -> function
  | `Not_found m -> fatal ?loc:m.loc (Unknown_modalcell m.value)
  | `Wrong_tgt ([ Wrap a ], m, Wrap b) ->
      fatal ?loc:m.loc ~severity:Asai.Diagnostic.Error
        (Mode_mismatch (`User, str, a, Some (`Htgt m.value), b))
  | `Wrong_src ([ Wrap a ], m, Wrap b) ->
      fatal ?loc:m.loc ~severity:Asai.Diagnostic.Error
        (Mode_mismatch (`User, str, a, Some (`Hsrc m.value), b))
  | `Wrong_tgt (modes, m, Wrap b) ->
      fatal ?loc:m.loc ~severity:Asai.Diagnostic.Error
        (Overloaded_mode_mismatch (str, m.value, `Tgt, modes, b))
  | `Wrong_src (modes, m, Wrap b) ->
      fatal ?loc:m.loc ~severity:Asai.Diagnostic.Error
        (Overloaded_mode_mismatch (str, m.value, `Src, modes, b))

(* After a "fatal" error, we allow continuing to typecheck other parts of the term that don't depend on that error and reporting any additional errors they produce.  Specifically, we introduce "mortal" errors, which will eventually kill the program, but allow it to continue doing more checking to accumulate more errors.  A mortal error should be raised instead of a fatal one if there is something sensible that could be returned to allow typechecking to continue elsewhere, e.g. a branch of a match statement that doesn't typecheck can be marked as failing while other branches can continue to be typechecked.  Reporting a mortal error is an effect instead of an exception.  The reported errors are collected by a handler (see [collect] and [failing_on_errors] below), such as the one around each command, which is "moribund" if at least one error has been reported inside it.  Some mortal errors leave nothing to mark as failed at all, e.g. if the user wrote ⤇ where ↦ was expected, in which case checking simply continues. *)

(* An error or other diagnostic that has been reported but whose reporting has been delayed by [collect] below.  Non-error diagnostics that are emitted with Asai's [emit] (such as warnings) are also delayed, so that they can be discarded along with errors if a computation is speculative. *)
type pending = [ `Mortal of Code.t Asai.Diagnostic.t | `Emitted of Code.t Asai.Diagnostic.t ]

type _ Effect.t +=
  | Mortal : Code.t Asai.Diagnostic.t -> unit Effect.t
  | Moribund : Code.t Asai.Diagnostic.t Bwd.t Effect.t

(* Select the errors from a list of pending diagnostics. *)
let pending_errors (ps : pending Bwd.t) : Code.t Asai.Diagnostic.t Bwd.t =
  Bwd.filter_map
    (function
      | `Mortal d -> Some d
      | `Emitted _ -> None)
    ps

(* Whether any errors have been reported inside the innermost [collect] or [failing_on_errors], such as the one around each command.  This is appropriate for deciding whether to display output that would only be meaningful if there were no errors at all. *)
let moribund () = not (Bwd.is_empty (perform Moribund))

(* Raise a mortal error whose diagnostic is already constructed. *)
let mortal_diagnostic d = perform (Mortal d)

(* Pass on a pending diagnostic outwards, as if it were reported again here. *)
let release_one = function
  | `Emitted d -> emit_diagnostic d
  | `Mortal d -> mortal_diagnostic d

let release (ps : pending Bwd.t) = Mbwd.miter (fun [ p ] -> release_one p) [ ps ]

(* There are two kinds of silent error, which are never displayed to the user since the real errors they come from are reported elsewhere.  A dependent error means that something depends on a part of the term that already failed, such as a failed match branch or a constant whose definition failed. *)
let is_dependent (d : Code.t Asai.Diagnostic.t) =
  match d.message with
  | Dependent _ -> true
  | _ -> false

(* The other kind of silent error is a fatalization error, which indicates that some errors have been reported as mortal, and the part of the term that they occurred in should now fail fatally.  When raising such an error, however, if *all* the mortal errors that it fatalizes were themselves dependent, then the failure should be considered dependent too. *)
let fatalize_with why errs =
  if Bwd.for_all is_dependent errs then fatal (Dependent why) else fatal (Fatalize why)

(* Whether a diagnostic is one of these two kinds of silent error. *)
let is_silent (d : Code.t Asai.Diagnostic.t) =
  match d.message with
  | Dependent _ | Fatalize _ -> true
  | _ -> false

(* Verify that among the list of errors and single error passed, there is at least one visible error.  Otherwise, replace the single error by an anomaly. *)
let not_all_silent what errs d =
  let errs = Snoc (errs, d) in
  if Bwd.for_all is_silent errs then
    let whys =
      Bwd_extra.to_list_map
        (fun (e : Code.t Asai.Diagnostic.t) ->
          match e.message with
          | Dependent why | Fatalize why -> why
          | _ -> "")
        errs in
    diagnostic ?loc:d.explanation.loc
      (Anomaly (what ^ " failed with only silent errors: " ^ String.concat ", " whys))
  else d

(* Raise a new mortal error.  Formatting the message of a diagnostic can raise a fatal dependent error, if it involves printing a term that depends on a part that already failed (see Unparse.printer).  If that happens while formatting the message of a mortal error, we convert the fatal dependent error to a mortal one, replacing the one we were trying to format.  However, we do not put the call to [mortal_diagnostic] inside the [try_with].  This means that if a mortal-error handler discontinues its continuation with a fatal error, that fatal error won't be caught here. *)
let mortal ?severity ?loc ?text ?backtrace ?extra_remarks msg =
  mortal_diagnostic
    (Delegate.try_with
       (fun () -> diagnostic ?severity ?loc ?text ?backtrace ?extra_remarks msg)
       ~fatal:(fun d -> if is_dependent d then d else fatal_diagnostic d))

(* Exceptions are used both for reporting errors and for nonlocal control flow.  For the latter we use this exception, with an extensible payload, to abandon an attempt at doing something, such as a typechecking attempt that will be redone in a different way.  The diagnostics reported during an abandoned attempt belong to it, so they are discarded along with it: in particular, [collect] discards rather than releases them when a [Backtrack] passes through it.  (See also Control.) *)
type backtrack = ..

exception Backtrack of backtrack

(* Delay all mortal errors reported by a callback, and all its emitted diagnostics.  Returns the result of the callback, or a fatal error it raised, together with everything reported inside it, in order.  Inside the callback, [moribund] refers only to these local errors.  If the body raises some other non-Asai exception, the locally delayed diagnostics are released outwards before re-raising the exception, so that they aren't lost; except that if it is a [Backtrack], they are discarded.  We also allow the caller to supply a passthrough test that lets some Asai diagnostics through the collector, preserving their fatal/mortal status; in the case of a fatal error propagated this way the delayed diagnostics are released first so that they aren't lost.  If the optional [emits_only] is true, collect only emitted non-errors and fail as soon as any mortal or fatal error is encountered, returning that error as the Error result (even if it was originally only mortal).  In that case the callback is abandoned by unwinding it with an exception, during which some cleanup code (such as an inner [collect]) may report more mortal errors; these are ignored, so that the error returned is the first one.

   This is an internal function that should not be called outside Reporter, except by white-box tests. *)
let collect ?passthrough ?(emits_only = false) (f : unit -> 'a) :
    ('a, Code.t Asai.Diagnostic.t) Result.t * pending Bwd.t =
  let exception Killed of Code.t Asai.Diagnostic.t in
  let killed = ref false in
  let pendings = ref Emp in
  let passes d =
    match passthrough with
    | Some test -> test d
    | None -> false in
  match
    (* The nesting of [try_with] and [try] doesn't matter, since one catches only fatal errors and emits and the other catches only Mortal and Moribund effects.  However, they do have to be nested inside the outer exception handler, since fatal errors are implemented as exceptions. *)
    Delegate.try_with
      ~emit:(fun d ->
        if passes d then emit_diagnostic d else pendings := Snoc (!pendings, `Emitted d))
      ~fatal:(fun d ->
        if passes d then (
          release !pendings;
          fatal_diagnostic d)
        else Result.Error d)
    @@ fun () ->
    try Ok (f ()) with
    | effect Mortal p, k ->
        if passes p then (
          mortal_diagnostic p;
          continue k ())
        else if emits_only then
          if !killed then continue k ()
          else (
            killed := true;
            discontinue k (Killed p))
        else (
          pendings := Snoc (!pendings, `Mortal p);
          continue k ())
    | effect Moribund, k -> continue k (pending_errors !pendings)
  with
  | result -> (result, !pendings)
  | exception Killed p -> (Error p, !pendings)
  | exception (Backtrack _ as exn) ->
      let bt = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace exn bt
  | exception exn ->
      let bt = Printexc.get_raw_backtrace () in
      release !pendings;
      Printexc.raise_with_backtrace exn bt

(* Run a callback that should fail if it reports any mortal errors, even if it returns a result.  This is appropriate for a unit of work, such as a command, that shouldn't take effect if it had any errors.  All errors are passed on outwards immediately, and if any such errors occurred, a (silent) fatal error is raised at the end.  Inside the callback, [moribund] refers only to the errors it has reported. *)
let failing_on_errors ?(why = "failing_on_errors") f =
  let errors = ref Emp in
  let result =
    try f () with
    | effect Mortal p, k ->
        errors := Snoc (!errors, p);
        perform (Mortal p);
        continue k ()
    | effect Moribund, k -> continue k !errors in
  match !errors with
  | Emp -> result
  | Snoc _ -> fatalize_with why !errors

(* [run] is like [failing_on_errors], delimiting a region whose reported errors make it fail at the end.  But it is outermost, never passing errors further out, and "reporting" all emissions and errors to appropriately-named handlers right away as they occur.  The [~emit] and [~mortal] handlers receive one diagnostic and return [unit].  The [~fatal] handler receives a bwd of *already-reported* mortal errors (in case it wants to summarize them in some way) along with one new fatal error, and must return the same type as the body.  If the body raises mortal errors but completes without a fatal error, [~fatal] is called with the silent fatal error [Fatalize]. *)
let run ?init_loc ?init_backtrace ~fatal ~mortal ~emit f =
  let errors : Code.t Asai.Diagnostic.t Bwd.t ref = ref Emp in
  Delegate.run ?init_loc ?init_backtrace ~emit ~fatal:(fun d -> fatal !errors d) @@ fun () ->
  try
    let result = f () in
    if Bwd.is_empty !errors then result else fatal !errors (diagnostic (Fatalize "run"))
  with
  | effect Mortal p, k ->
      mortal p;
      errors := Snoc (!errors, p);
      continue k ()
  | effect Moribund, k -> continue k !errors

(* We can locally declare that fatal errors should become merely mortal, so that we can continue to find more.  This catches a fatal error raised by the callback and reports it as mortal instead, returning a fallback result, so that the error can be accumulated by an outer handler along with any others.  (Compare [fatalize_with] and [failing_on_errors], which go in the other direction.)  We also allow a filter that passes some fatal errors through as fatal.  *)
let mortalize ~fallback ?passthrough f =
  Delegate.try_with
    ~fatal:(fun err ->
      match passthrough with
      | Some test when test err -> fatal_diagnostic err
      | _ ->
          mortal_diagnostic err;
          fallback ())
    f

(* Sometimes we may want to run some code speculatively, and if it fails try something else, such that if the second try succeeds the errors in the first try are completely discarded.  We can define this [speculate] in terms of [collect].  However, we always want to report bugs in Narya, even if they appear in a speculative branch, so we give [collect] a [passthrough] argument that lets bugs through.  [speculate] considers itself to have failed if any mortal errors were reported.  Its return value is either a success, together with any emitted diagnostics containing no mortal errors, or a list of pending diagnostics containing at least one mortal error (a fatal error being included as a mortal one).  In both cases, the caller should either discard or [release] the pending diagnostics. *)
let speculate (f : unit -> 'a) : ('a * pending Bwd.t, pending Bwd.t) Result.t =
  match collect ~passthrough:is_bug f with
  | Ok x, ps when Bwd.is_empty (pending_errors ps) -> Ok (x, ps)
  | Ok _, ps -> Error ps
  | Error e, ps -> Error (Snoc (ps, `Mortal e))

(* [capture] is like [speculate], but in the case of success it releases the pending diagnostics immediately. *)
let capture (f : unit -> 'a) : ('a, pending Bwd.t) Result.t =
  match speculate f with
  | Ok (x, ps) ->
      release ps;
      Ok x
  | Error ps -> Error ps

(* Report errors captured by [capture] or [speculate], and then fail silently since they were collectively fatal.  Note that this should only be passed a list containing at least one mortal error, such as [capture] and [speculate] return when they fail. *)
let replay (ps : pending Bwd.t) : 'a =
  release ps;
  fatalize_with "replay" (pending_errors ps)

(* Like [capture], but if there are any errors, discard them and return the result of a fallback computation.  Since the result is going to be discarded anyway, we give up as soon as the first error is reported, rather than continuing on to collect more of them; thus [moribund] is always false inside the callback.  Emitted diagnostics are collected and passed on only in the case of success.  Bugs stop the callback like any other error, but they are not discarded: we report them as mortal errors before falling back, so that the bug is seen and the enclosing command fails, but checking can go on. *)
let discard_errors (f : unit -> 'a) ~(fallback : unit -> 'a) : 'a =
  match collect ~emits_only:true f with
  | Ok x, ps ->
      release ps;
      x
  | Error d, _ ->
      if is_bug d then mortal_diagnostic d;
      fallback ()

(* Another thing we may want to do is to catch some *specific* fatal errors and either recover from them or replace them by a different error.  For instance, the specific error may be a missing De Bruijn level, which would normally be a bug, but is interpreted by a specific caller as a failure of an occurs-check.  For this we use Asai's [try_with] (included above from [Delegate]), whose [fatal] handler can return a result, re-raise the error with [fatal_diagnostic], or raise a different one.  This deliberately doesn't see mortal errors: a mortal error means that something inside has already failed and been dealt with locally, so it's not a failure of the callback as a whole.  In particular, it doesn't affect what [moribund] sees.  To ask whether a callback succeeded at all, without any errors, use [capture] instead. *)

(* When displaying an accumulated list of errors, we display all the constituent errors, except for the silent ones.  Except that if all the errors were silent, we report where the silent ones came from. *)

module Terminal = Asai.Tty.Make (Code)

let display ?use_ansi ?output (e : Code.t Asai.Diagnostic.t) =
  try_with ~fatal:(fun _ -> ()) @@ fun () ->
  if not (is_silent e) then Terminal.display ?use_ansi ?output e
