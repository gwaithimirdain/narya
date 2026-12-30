open Bwd
open Util
open Dim
open Modal
include Energy
include Indices

type 'a located = 'a Asai.Range.located

let locate_opt = Asai.Range.locate_opt
let locate_map f ({ value; loc } : 'a located) = locate_opt loc (f value)

(* Raw (unchecked) terms, using intrinsically well-scoped De Bruijn indices, and separated into synthesizing terms and checking terms.  These match the user-facing syntax rather than the internal syntax.  In particular, applications, abstractions, and pi-types are all unary, there is only one universe, and the only operator actions are refl (including Id) and sym. *)

(* Where an ImplicitApp gets its implicit first argument: the type being checked against itself, or the argument at the given (0-based) position of the constant that type is an application of, such as P in "forall ℕ P".  This is a stopgap until we have unification. *)
type implicit_source = [ `Goal | `Goal_arg of int ]

(* The tokens that would end a term at the position of a hole, such as the next token of an enclosing notation, so that a term solving the hole can be re-parsed there to decide whether it needs parentheses.  Tokens are a notion of the parser, so Core doesn't know their type: the parser extends this type with a constructor carrying them (Parser.Token.Stops). *)
type hole_stops = ..

module rec Make : functor (I : Indices) -> sig
  module Namevec : module type of Namevec (I)
  module Patternvars : module type of Patternvars (I)
  include module type of Namevec.P

  type 'a index = 'a I.index * string option

  type _ synth =
    | Var : 'a index -> 'a synth
    | Const : Constant.t -> 'a synth
    | Field :
        'a synth located
        * [ `Name of string * int list | `Int of int ]
        * string located list located option
        -> 'a synth
    | Key : 'a synth located * string list located -> 'a synth
    | Pi :
        ('a, 'b Fwn.suc, 'ab) Namevec.t
        * string located list located
        * 'a check located
        * 'ab check located
        -> 'a synth
    | HigherPi :
        ('a, 'b Fwn.suc, 'ab) Namevec.t
        * string located list located
        * 'a synth located
        * 'ab synth located
        -> 'a synth
    | InstHigherPi :
        'n D.pos * ('a, 'b, 'ab) tel * ('ab, 'c, 'abc) Namevec.t * 'abc check located
        -> 'a synth
    | App :
        'a check located * 'a check option located * [ `Implicit | `Explicit ] located
        -> 'a synth
    | Asc : 'a check located * 'a check located -> 'a synth
    | AscLam :
        I.name located * string located list located * 'a check located * 'a I.suc synth located
        -> 'a synth
    | UU : 'mode Mode.t -> 'a synth
    | Let : {
        modality : string located list located;
        tm : 'a synth located;
        pattern : ('a, 'b) let_pattern located;
        body : 'b check located;
      }
        -> 'a synth
    | Letrec : ('a, 'b, 'ab) tel * ('ab check located, 'b) Vec.t * 'ab check located -> 'a synth
    | Letonly : 'k D.t * ('a, 'e) letonly_clauses * 'e synth located -> 'a synth
    | Act : string located * deg_spec * 'a check located option -> 'a synth
    | Match : {
        tm : 'a synth located;
        window : string located list located option;
        sort : [ `Implicit | `Explicit of 'a check located | `Nondep of int located option ];
        branches : (Constr.t, 'a branch) Abwd.t;
        refutables : 'a refutables option;
        highers : bool ref located list;
      }
        -> 'a synth
    | Split : {
        tm : 'a synth located;
        window : string located list located option;
        labels : (string option located * [ `Var | `Dot ]) list;
        xs : ('a, 'b, 'ab) Patternvars.t located;
        body : 'ab check located;
        sort : [ `Implicit | `Nondep | `Explicit of 'a check located ];
        highers : bool ref located list;
      }
        -> 'a synth
    | Fail : Reporter.Code.t -> 'a synth
    | ImplicitSApp : 'a synth located * Asai.Range.t option * 'a synth located -> 'a synth
    | SFirst :
        ([ `Data of Constr.t list | `Codata of string list | `Any ] * 'a synth * bool) list
        * 'a synth option
        -> 'a synth
    | Calc :
        'a synth located
        * ('a check located * ('a check located * [ `Plain | `Reversed ]) option) list
        -> 'a synth

  and _ check =
    | Synth : 'a synth -> 'a check
    | Lam : {
        name : I.name located;
        cube : [ `Cube of (D.wrapped * Asai.Range.t option) option ref | `Normal ] located;
        implicit : [ `Explicit | `Implicit ];
        dom : (string located list located * 'a check located option) option;
        body : 'a I.suc check located;
      }
        -> 'a check
    | Struct :
        ('s, 'et) eta
        * ((string * string list) option located
          * [ `Normal | `Cube ] located
          * 'a check option located)
          Bwd.t
        -> 'a check
    | Constr :
        Constr.t located * ('a check located * [ `Implicit | `Explicit ] located) list
        -> 'a check
    | Numeral : Q.t -> 'a check
    | Empty_co_match : 'a check
    | Data : (Constr.t located * 'a dataconstr located) Bwd.t * Variables.hints -> 'a check
    | Codata : (Field.wrapped located * 'a codatafield) Bwd.t * Variables.hints -> 'a check
    | Record :
        ('a, 'c, 'ac) Namevec.t located * ('ac, 'd, 'acd) tel * opacity * Variables.hints
        -> 'a check
    | SelfRecord :
        (Field.wrapped located * 'a codatafield) Bwd.t * opacity * Variables.hints
        -> 'a check
    | Refute :
        ('a synth located * string located list located option) list * [ `Explicit | `Implicit ]
        -> 'a check
    | Hole : {
        scope : 'a I.scope;
        loc : Asai.Range.t;
        li : No.interval;
        ri : No.interval;
        stops : hole_stops;
        num : int ref;
      }
        -> 'a check
    | Realize : 'a check -> 'a check
    | ImplicitApp :
        'a synth located * implicit_source * (Asai.Range.t option * 'a check located) list
        -> 'a check
    | Embed : 'a I.embed -> 'a check
    | First :
        ([ `Data of Constr.t list | `Codata of string list | `Any ] * 'a check * bool) list
        -> 'a check
    | Oracle : 'a check located -> 'a check
    | Weaken : 'a check * ('a I.suc, 'b) Eq.t -> 'b check

  and _ branch =
    | Branch :
        ('a, 'b, 'ab) Patternvars.t located
        * [ `Normal of Asai.Range.t option | `Cube of bool ref located list ] list
        * 'ab I.scope option
        * 'ab check located
        -> 'a branch

  and _ dataconstr = Dataconstr : ('a, 'b, 'ab) tel * 'ab check located option -> 'a dataconstr

  and _ codatafield =
    | Codatafield :
        I.name
        * string located list located option
        * 'a check located option
        * 'a I.suc check located
        -> 'a codatafield

  and 'a refutables = {
    refutables :
      'b 'ab.
      ('a, 'b, 'ab) Namevec.P.bplus -> ('ab synth located * string located list located option) list;
  }

  and (_, _, _) tel =
    | Emp : ('a, Fwn.zero, 'a) tel
    | Ext :
        I.name located * string located list located * 'a check located * ('a I.suc, 'b, 'ab) tel
        -> ('a, 'b Fwn.suc, 'ab) tel
    | Same : I.name located * ('a I.suc, 'b, 'ab) tel -> ('a, 'b Fwn.suc, 'ab) tel

  and (_, _) letonly_clauses =
    | No_clauses : ('a, I.emp) letonly_clauses
    | Clause :
        ('a, 'e) letonly_clauses
        * I.name
        * string located list located
        * 'e check located
        * 'a check located
        -> ('a, 'e I.suc) letonly_clauses
    | Lock_clause :
        ('a, 'e) letonly_clauses * string located list located
        -> ('a, 'e) letonly_clauses
    | Key_clause : ('a, 'e) letonly_clauses * string list located -> ('a, 'e) letonly_clauses

  and (_, _) let_pattern =
    | Let_var : I.name located -> ('a, 'a I.suc) let_pattern
    | Let_blank : Asai.Range.t option -> ('a, 'a) let_pattern
    | Let_tuple : ('a, 'b) tuple_pattern located -> ('a, 'b) let_pattern

  and (_, _) tuple_pattern =
    | Tuple_end : ('a, 'a) tuple_pattern
    | Tuple_component :
        string option located * ('a, 'b) let_pattern * ('b, 'c) tuple_pattern
        -> ('a, 'c) tuple_pattern
    | Tuple_dot :
        string option located * Asai.Range.t option * ('a, 'b) tuple_pattern
        -> ('a, 'b) tuple_pattern

  val fwn_of_tel : ('a, 'b, 'c) tel -> 'b Fwn.t
  val mods_of_tel : ('a, 'b, 'c) tel -> string located list located list
end =
functor
  (I : Indices)
  ->
  struct
    module Namevec = Namevec (I)
    module Patternvars = Patternvars (I)
    include Namevec.P

    (* A raw De Bruijn index is a well-scoped (backwards) natural number (or, more generally, an element of I.index) together with a possible face, as a string.  During typechecking we will interpret the face, if given, according to the dimension of the variable as a "cube variable", and compile the combination into a more strongly well-scoped kind of index. *)
    type 'a index = 'a I.index * string option

    (* Synthesizable raw terms *)
    type _ synth =
      | Var : 'a index -> 'a synth
      | Const : Constant.t -> 'a synth
      (* A field projection from a possibly-higher-coinductive type comes with a suffix that is a string of integers, denoting a partial bijection between n and m that is total on n.  This is the same as an injection from n to m, or equivalently an insertion of n into m∖l to produce m, where l = image(n). *)
      (* A modal field projection additionally records the name of the locking modality (the left adjoint of the field's adjunction), specified by the user with a modal variable ascription such as "(x : f | _) .fld". *)
      | Field :
          'a synth located
          * [ `Name of string * int list | `Int of int ]
          * string located list located option
          -> 'a synth
      (* A modal key operation applied postfix to a synthesizing term, written "x #a.b.c".  The dot-separated pieces of the key name are stored as strings, to be resolved into a 2-cell at typechecking time. *)
      | Key : 'a synth located * string list located -> 'a synth
      (* A pi-type binding one or more variables, all with the same domain, such as "(x y : A) → B".  The domain is stored only once, in the outer scope, so it is processed and typechecked only once. *)
      | Pi :
          ('a, 'b Fwn.suc, 'ab) Namevec.t
          * string located list located
          * 'a check located
          * 'ab check located
          -> 'a synth
      (* Similarly, a higher pi-type can bind several variables with the same domain. *)
      | HigherPi :
          ('a, 'b Fwn.suc, 'ab) Namevec.t
          * string located list located
          * 'a synth located
          * 'ab synth located
          -> 'a synth
      (* An n-dimensional pi-type, fully instantiated, with all its domains supplied.  The dimension 'n is the outer (unfiltered) dimension; the domains form a telescope whose length must match the number of faces of the *filtered* dimension, which is not known until typechecking (since parsing the modality annotations requires knowing the modes).  The primary (last) domain can be shared by some further variables, such as y in "(x y : A) →⁽ᵉ⁾ B", each of which forms another such pi-type with that single domain.  This is only possible when the filtered dimension has only one face, i.e. when the arity is zero or the modality filters out the dimension, so that there are no boundary domains. *)
      | InstHigherPi :
          'n D.pos * ('a, 'b, 'ab) tel * ('ab, 'c, 'abc) Namevec.t * 'abc check located
          -> 'a synth
      (* The location of the implicitness flag is, in the implicit case, the location of the braces surrounding the implicit argument. *)
      | App :
          'a check located * 'a check option located * [ `Implicit | `Explicit ] located
          -> 'a synth
      | Asc : 'a check located * 'a check located -> 'a synth
      (* Abstraction with ascribed variable and synthesizing body.  Currently can't be a cube or implicit.  *)
      | AscLam :
          I.name located * string located list located * 'a check located * 'a I.suc synth located
          -> 'a synth
      (* A universe knows its mode. *)
      | UU : 'mode Mode.t -> 'a synth
      (* A Let can either synthesize or (sometimes) check.  It synthesizes only if its body also synthesizes, but we wait until typechecking type to look for that, so that if it occurs in a checking context the body can also be checking.  Thus, we make it a "synthesizing term".  The term being bound must also synthesize; the shorthand notation "let x : A := M" is expanded during parsing to "let x := M : A".  A let-binding of a tuple pattern binds its variables in textual order; each is let-bound to the corresponding projection of the (single) value of M. *)
      | Let : {
          modality : string located list located;
          tm : 'a synth located;
          pattern : ('a, 'b) let_pattern located;
          body : 'b check located;
        }
          -> 'a synth
      (* Letrec has a telescope of types, so that each can depend on the previous ones, and an equal-length vector of bound terms, all in the context extended by all the variables being bound, plus a body that is also in that context. *)
      | Letrec : ('a, 'b, 'ab) tel * ('ab check located, 'b) Vec.t * 'ab check located -> 'a synth
      (* Letonly has a dimension, a list of clauses, and a body in the context of only the variables bound by the clauses.  The bound terms form a substitution of that dimension into the context of the types.  The body must synthesize, since the type of the whole let-only is obtained by substituting the bound terms into its type. *)
      | Letonly : 'k D.t * ('a, 'e) letonly_clauses * 'e synth located -> 'a synth
      (* An Act can also often check, but can also synthesizes if its body does.  Its degeneracy is stored as the user wrote it, since the directions of its numbered positions are those of the dimension of its argument (or of the type it is checked against).  *)
      | Act : string located * deg_spec * 'a check located option -> 'a synth
      (* A Match can also sometimes check, but synthesizes if it has an explicit return type or if it is nondependent and its first branch synthesizes. *)
      | Match : {
          tm : 'a synth located;
          (* An optionally specified window modality *)
          window : string located list located option;
          (* Implicit means no "return" statement was given, so Narya has to guess what to do.  Explicit means a "return" statement was given with a motive.  "Nondep" means a placeholder return statement like "_ ↦ _" was given, indicating that a non-dependent matching is intended (to silence hints about fallback from the implicit case).  It records the number of variables in the placeholder motive, to check against the number of indices plus one; this is omitted for matches generated by the parser, which doesn't know the number of indices. *)
          sort : [ `Implicit | `Explicit of 'a check located | `Nondep of int located option ];
          branches : (Constr.t, 'a branch) Abwd.t;
          refutables : 'a refutables option;
          (* If this is the "master" controlling match in a family of matches generated by a multiple/deep match, record all the toggles for all the ⤇ matches to check that they actually contain something higher-dimensional *)
          highers : bool ref located list;
        }
          -> 'a synth
      (* A match against a tuple pattern, "match tm [ (x, y) ↦ body ]", which splits an element of a record type into its fields.  Since it has only one branch, we store the data of that branch directly (see branch): the components of the tuple, each with its label if any, which are either variables or dots "." for modally filtered fields (as in a tuple); its pattern variables, one for each variable component; and the body.  A split is always zero-dimensional, binding ordinary variables, so unlike a branch it has no cube flag: a ⤇ in its branch is only a toggle, like that of a zero-dimensional match, which is valid only if some other match in the same family is higher-dimensional (see highers).  (Deeper patterns in the components are compiled by the parser into further matches against those variables.) *)
      | Split : {
          tm : 'a synth located;
          window : string located list located option;
          labels : (string option located * [ `Var | `Dot ]) list;
          xs : ('a, 'b, 'ab) Patternvars.t located;
          body : 'ab check located;
          (* Whether to try to split a variable discriminee, refining the context, or to bind the projections of the discriminee non-dependently (to silence hints, as for a match), or to use an explicit motive, as for a match. *)
          sort : [ `Implicit | `Nondep | `Explicit of 'a check located ];
          (* As for a match, if this is the "master" controlling match in a family of matches generated by a deep match, the toggles for all the ⤇ matches. *)
          highers : bool ref located list;
        }
          -> 'a synth
      | Fail : Reporter.Code.t -> 'a synth
      (* Pass the synthesized type of an argument as an implicit first argument of a function. *)
      | ImplicitSApp : 'a synth located * Asai.Range.t option * 'a synth located -> 'a synth
      (* Try several terms, testing for each whether the synthesized type of the specified term has certain constructors or fields. *)
      | SFirst :
          ([ `Data of Constr.t list | `Codata of string list | `Any ] * 'a synth * bool) list
          * 'a synth option
          -> 'a synth
      (* Chain of equational reasoning.  Each step has a term and an optional proof.  A proof marked `Reversed proves the equality in the opposite orientation. *)
      | Calc :
          'a synth located
          * ('a check located * ('a check located * [ `Plain | `Reversed ]) option) list
          -> 'a synth

    (* Checkable raw terms *)
    and _ check =
      | Synth : 'a synth -> 'a check
      (* An abstraction knows whether it is a cube abstraction (⤇) or a normal one (↦).  In the former case it stores an optional dimension, so that multiple variables in the same abstraction (x y ⤇) can be enforced to be the same dimension, and the location of the previous variable that set the dimension. *)
      | Lam : {
          name : I.name located;
          cube : [ `Cube of (D.wrapped * Asai.Range.t option) option ref | `Normal ] located;
          implicit : [ `Explicit | `Implicit ];
          (* An abstraction can have its variable ascribed to a type.  If in addition the body is synthesizing, then it is a synthesizing term called AscLam.  If the body is only checking, then it's still a Lam, but with a "dom" supplied here.  The "dom" can also specify only a modality, without a type, which happens for the typed binders of user notations: there the type is also an argument of the head of the notation, so we don't want to check it twice. *)
          dom : (string located list located * 'a check located option) option;
          body : 'a I.suc check located;
        }
          -> 'a check
      (* A "Struct" is our current name for both tuples and comatches, which share a lot of their implementation even though they are conceptually and syntactically distinct.  Those with eta=`Eta are tuples, those with eta=`Noeta are comatches.  The label of each field is an option so as to include any unlabeled fields, with their relative order to the labeled ones.  The field hasn't been interned to an intrinsic dimension yet (that depends on what it checks against), so it's just a string name, plus a list of strings to indicate a pbij for higher fields.  We also store whether they were defined with a ↦ or a ⤇.  This is a list rather than an Abwd because a label could be duplicated, which is reported when typechecking.  A component written as a dot "." is None: it asserts that its field is modally filtered away at the dimension of the tuple or comatch, so that unlabeled components after it can be assigned to the later fields. *)
      | Struct :
          ('s, 'et) eta
          * ((string * string list) option located
            * [ `Normal | `Cube ] located
            * 'a check option located)
            Bwd.t
          -> 'a check
      (* The arguments of a constructor application.  In the higher-dimensional case the user may optionally supply the redundant boundary arguments of each argument's cube, as implicit arguments preceding the explicit top-dimensional one; they are then checked against the boundary extracted from the type being checked against. *)
      | Constr :
          Constr.t located * ('a check located * [ `Implicit | `Explicit ] located) list
          -> 'a check
      | Numeral : Q.t -> 'a check
      (* "[]", which could be either an empty pattern-matching lambda or an empty comatch *)
      | Empty_co_match : 'a check
      (* As for a Struct, the constructor names might not be distinct.  The location of each constructor is that of its name together with its arguments. *)
      | Data : (Constr.t located * 'a dataconstr located) Bwd.t * Variables.hints -> 'a check
      (* A codatatype binds one more "self" variable in the types of each of its fields.  For a higher-dimensional codatatype (like a codata version of Gel), this becomes a cube of variables.  The field also knows its dimension already.  As for a Struct, the field names might not be distinct. *)
      | Codata : (Field.wrapped located * 'a codatafield) Bwd.t * Variables.hints -> 'a check
      (* A record type binds its "self" variable namelessly, exposing it to the user by additional variables that are bound locally to its fields.  This can't be "cubeified" as easily, so we have the user specify a list of ordinary variables to be its boundary.  Thus, in practice below 'c must be a number of faces associated to a dimension, but the parser doesn't know the dimension, so it can't ensure that.  The unnamed internal variable is included as the last one. *)
      | Record :
          ('a, 'c, 'ac) Namevec.t located * ('ac, 'd, 'acd) tel * opacity * Variables.hints
          -> 'a check
      (* There's also a notation for record types that uses self variables like codata. *)
      | SelfRecord :
          (Field.wrapped located * 'a codatafield) Bwd.t * opacity * Variables.hints
          -> 'a check
      (* Empty match against the first one of the arguments belonging to an empty type.  Each argument carries an optional window modality. *)
      | Refute :
          ('a synth located * string located list located option) list * [ `Explicit | `Implicit ]
          -> 'a check
      (* A hole must store the entire "state" from when it was entered, so that the user can later go back and fill it with a term that would have been valid in its original position.  This includes the variables in lexical scope, which are available only during parsing, so we store them here at that point.  During typechecking, when the actual metavariable is created, we save the lexical scope along with its other context and type data.  A hole also stores its source location so that proofgeneral can create an overlay at that place, and the notation tightnesses of the hole location and the tokens that would end a term there (such as the next token of an enclosing notation), so that a solution can be tested for whether it must be parenthesized. *)
      | Hole : {
          scope : 'a I.scope;
          loc : Asai.Range.t;
          li : No.interval;
          ri : No.interval;
          stops : hole_stops;
          num : int ref;
        }
          -> 'a check
      (* Force a leaf of the case tree *)
      | Realize : 'a check -> 'a check
      (* Pass the type being checked against, or one of the arguments of the constant it is an application of, as the implicit first argument of a function. *)
      | ImplicitApp :
          'a synth located * implicit_source * (Asai.Range.t option * 'a check located) list
          -> 'a check
      (* Embed an arbitrary object *)
      | Embed : 'a I.embed -> 'a check
      (* Try several terms, testing for each whether the goal type has certain constructors or fields. *)
      | First :
          ([ `Data of Constr.t list | `Codata of string list | `Any ] * 'a check * bool) list
          -> 'a check
      (* Check a term, but then verify its correctness with an external oracle. *)
      | Oracle : 'a check located -> 'a check
      (* Lift a term to a longer context *)
      | Weaken : 'a check * ('a I.suc, 'b) Eq.t -> 'b check

    (* The location of the pattern variables is that of the whole pattern.  The location of the cube flag is that of the mapsto. *)
    and _ branch =
      | Branch :
          ('a, 'b, 'ab) Patternvars.t located
          (* In a deep or multiple match, several branches written by the user can share this one, so we store the abstraction symbols of all of them.  The ref argument to `Cube records whether any of the matches in this ⤇ group are *actually* higher-dimensional, so we can raise an error if they're not. *)
          * [ `Normal of Asai.Range.t option | `Cube of bool ref located list ] list
          (* In a deep or multiple match, several branches written by the user can share an outer branch, whose pattern variables are then named by the first of them.  Once we get to a branch belonging to only one of those written by the user, we store here the names that it gives to all the variables in scope, to replace those. *)
          * 'ab I.scope option
          * 'ab check located
          -> 'a branch

    (* *)
    and _ dataconstr = Dataconstr : ('a, 'b, 'ab) tel * 'ab check located option -> 'a dataconstr

    (* A field of a codatatype has a self variable and a type.  At the raw level we don't need any more information about higher fields. *)
    (* A codata field records the name of the locking modality (the left adjoint of its adjunction), if any, specified by the user with a modal ascription of the self variable such as "(x :f| _) .fld : A".  The type can be supplied instead of a placeholder. *)
    and _ codatafield =
      | Codatafield :
          I.name
          * string located list located option
          * 'a check located option
          * 'a I.suc check located
          -> 'a codatafield

    (* A raw match stores the information about the pattern variables available from previous matches that could be used to refute missing cases.  But it can't store them as raw terms, since they have to be in the correct context extended by the new pattern variables generated in any such case.  So it stores them as a callback that puts them in any such extended context.  Like the arguments of a Refute, each carries an optional window modality. *)
    and 'a refutables = {
      refutables :
        'b 'ab. ('a, 'b, 'ab) bplus -> ('ab synth located * string located list located option) list;
    }

    (* An ('a, 'b, 'ab) tel is a raw telescope of length 'b in context 'a, with 'ab = 'a+'b the extended context. *)
    and (_, _, _) tel =
      | Emp : ('a, Fwn.zero, 'a) tel
      | Ext :
          I.name located * string located list located * 'a check located * ('a I.suc, 'b, 'ab) tel
          -> ('a, 'b Fwn.suc, 'ab) tel
      (* Another variable with the same modality and type as the previous entry, such as y in "(x y : A)".  The type is stored only once, in the scope outside all the variables that share it, so it is processed and typechecked only once.  This can only follow an Ext or another Same. *)
      | Same : I.name located * ('a I.suc, 'b, 'ab) tel -> ('a, 'b Fwn.suc, 'ab) tel

    (* The clauses of a let-only in ambient context 'a, binding the variables of the body context 'e, as a backwards list.  An ordinary clause has a variable, a modality, a type in the body context so far, and a bound term in the ambient context.  A lock clause has a modality, by which the body context so far is locked; and a key clause has the name of a key, which acts on the bound terms so far.  When checking, we start from the right in the ambient context, peeling off its locks as we pass lock and key clauses. *)
    and (_, _) letonly_clauses =
      | No_clauses : ('a, I.emp) letonly_clauses
      | Clause :
          ('a, 'e) letonly_clauses
          * I.name
          * string located list located
          * 'e check located
          * 'a check located
          -> ('a, 'e I.suc) letonly_clauses
      | Lock_clause :
          ('a, 'e) letonly_clauses * string located list located
          -> ('a, 'e) letonly_clauses
      | Key_clause : ('a, 'e) letonly_clauses * string list located -> ('a, 'e) letonly_clauses

    (* The pattern for a let-binding is either a variable (perhaps anonymous) or a tuple pattern. *)
    and (_, _) let_pattern =
      | Let_var : I.name located -> ('a, 'a I.suc) let_pattern
      | Let_blank : Asai.Range.t option -> ('a, 'a) let_pattern
      | Let_tuple : ('a, 'b) tuple_pattern located -> ('a, 'b) let_pattern

    (* A tuple pattern is a list of components, each with an optional field label, extending the scope 'a to 'b by the variables it binds, in textual order, whose components are let patterns as above. *)
    and (_, _) tuple_pattern =
      | Tuple_end : ('a, 'a) tuple_pattern
      | Tuple_component :
          string option located * ('a, 'b) let_pattern * ('b, 'c) tuple_pattern
          -> ('a, 'c) tuple_pattern
      (* A dot "." component, which binds nothing, asserts that its field is modally filtered away at the dimension of the bound term, as in a tuple. *)
      | Tuple_dot :
          string option located * Asai.Range.t option * ('a, 'b) tuple_pattern
          -> ('a, 'b) tuple_pattern

    (* The length of a telescope is a forwards nat. *)
    let rec fwn_of_tel : type a b c. (a, b, c) tel -> b Fwn.t = function
      | Emp -> Zero
      | Ext (_, _, _, tel) -> Suc (fwn_of_tel tel)
      | Same (_, tel) -> Suc (fwn_of_tel tel)

    (* The modality annotations of the entries of a telescope. *)
    let mods_of_tel : type a b c. (a, b, c) tel -> string located list located list =
      let rec go : type a b c.
          string located list located option -> (a, b, c) tel -> string located list located list =
       fun prev -> function
         | Emp -> []
         | Ext (_, modality, _, tel) -> modality :: go (Some modality) tel
         | Same (_, tel) -> (
             match prev with
             | Some modality -> modality :: go prev tel
             | None -> Reporter.fatal (Anomaly "Same at the start of a telescope")) in
      fun tel -> go None tel
  end

module Indexed = Make (DeBruijnIndices)

(* We supply a generic name-resolution module that turns explicit names into De Bruijn indices, threading through a scope of bound variables.  In fact, it is more straightforward to implement a general translation operation that turns raw terms for one implementation of Indices into those for another.  For this we need an additional parameter module.  *)

module type Resolver = sig
  module I1 : Indices
  module I2 : Indices

  module T1 : module type of struct
    include Make (I1)
  end

  module T2 : module type of struct
    include Make (I2)
  end

  type ('a1, 'a2) scope

  (* What we need is basically the ability to look up names and indices to translate them.  Typically this will be a vector of explicit names used to translate in one direction or the other between names and nat-indices.  *)
  val reindex : ('a1, 'a2) scope -> 'a1 I1.index -> ('a2 I2.index, Reporter.Code.t) Result.t
  val rename : ('a1, 'a2) scope -> I1.name -> I2.name

  (* We also need to be able to translate the 'scopes' that appear in Holes and match branches. *)
  val rescope : ('a1, 'a2) scope -> 'a1 I1.scope -> 'a2 I2.scope

  (* This is how we pass to the empty scope, for the types and body of a let-only. *)
  val empty : ('a1, 'a2) scope -> (I1.emp, I2.emp) scope

  (* This is how we extend a scope when passing under a binder. *)
  val snoc : ('a1, 'a2) scope -> I1.name -> ('a1 I1.suc, 'a2 I2.suc) scope

  (* Remove the last element of a scope *)
  type (_, _) pop = Pop : ('a1, 'a2) scope * ('a2 I2.suc, 'a2s) Eq.t -> ('a1, 'a2s) pop

  val pop : ('a1 I1.suc, 'a2) scope -> ('a1, 'a2) pop

  (* This is for annotations and saving all the seen scopes. *)
  val visit : ('a1, 'a2) scope -> 'a2 T2.check located -> unit

  (* Deal with embedded objects, possibly recursively *)
  val embed : ('a1, 'a2) scope -> 'a1 I1.embed -> ('a1 T1.check, 'a2 T2.check) Either.t
end

(* Resolution is basically a straightforward structural induction that walks the terms, extending the scope as it goes. *)
module Resolve (R : Resolver) = struct
  (* We can't make things more concise with aliases like
       module I1 = R.I1
     because module aliases are not preserved by functors: F(I1) will not be equal to F(R.I1). *)

  (* The result of renaming the pattern variables of a match branch: the renamed variables, in the target index type, along with the scope extended by them. *)
  type (_, _, _) resolve_pv =
    | Resolve_pv :
        ('a2, 'b, 'ab2) R.T2.Patternvars.t * ('ab1, 'ab2) R.scope
        -> ('a2, 'b, 'ab1) resolve_pv

  (* The result of resolving the clauses of a let-only, along with the scope of its body. *)
  type (_, _) resolve_letonly =
    | Letonly_clauses :
        ('a2, 'e2) R.T2.letonly_clauses * ('e1, 'e2) R.scope
        -> ('a2, 'e1) resolve_letonly

  (* The result of resolving a tuple pattern or one of its components, along with the scope extended by its variables. *)
  type (_, _) resolve_tuple =
    | Resolve_tuple : ('a2, 'b2) R.T2.tuple_pattern * ('b1, 'b2) R.scope -> ('a2, 'b1) resolve_tuple

  type (_, _) resolve_let_pattern =
    | Resolve_let_pattern :
        ('a2, 'b2) R.T2.let_pattern * ('b1, 'b2) R.scope
        -> ('a2, 'b1) resolve_let_pattern

  let rec append : type a1 a2 b ab1 ab2.
      (a1, a2) R.scope ->
      (a1, b, ab1) R.T1.Namevec.t ->
      (a2, b, ab2) R.T2.bplus ->
      (ab1, ab2) R.scope =
   fun ctx xs ab2 ->
    match xs with
    | [] ->
        let Eq = R.T2.bplus_zero ab2 in
        ctx
    | x :: xs ->
        let ab2 = R.T2.bplus_suc ab2 in
        append (R.snoc ctx x.value) xs ab2

  let rec renames : type a1 a2 b ab1 ab2.
      (a1, a2) R.scope ->
      (a1, b, ab1) R.T1.Namevec.t ->
      (a2, b, ab2) R.T2.bplus ->
      (a2, b, ab2) R.T2.Namevec.t =
   fun ctx xs ab ->
    match xs with
    | [] ->
        let Eq = R.T2.bplus_zero ab in
        []
    | { value = x; loc } :: xs ->
        let ab = R.T2.bplus_suc ab in
        locate_opt loc (R.rename ctx x) :: renames (R.snoc ctx x) xs ab

  let rec synth : type a1 a2. (a1, a2) R.scope -> a1 R.T1.synth located -> a2 R.T2.synth located =
   fun ctx tm ->
    let newtm : a2 R.T2.synth =
      match tm.value with
      | Var (name, fa) -> (
          (* Here's the important resolution bit: we "look up" names in the scope (although at this point that is just an abstract operation supplied by the caller), and insert an error in case of failure.  Note that we store the error in the term rather than raising it immediately; a caller who wants to raise it immediately can do that in the function 'scope_error' instead of returning it. *)
          match R.reindex ctx name with
          | Ok ix -> Var (ix, fa)
          | Error e -> Fail e)
      | Const c -> Const c
      | Field (tm, fld, lock) -> Field (synth ctx tm, fld, lock)
      | Key (tm, parts) -> Key (synth ctx tm, parts)
      | Pi (xs, modality, dom, cod) ->
          let (Bplus ab2) = R.T2.bplus (R.T1.Namevec.length xs) in
          Pi (renames ctx xs ab2, modality, check ctx dom, check (append ctx xs ab2) cod)
      | HigherPi (xs, modality, dom, cod) ->
          let (Bplus ab2) = R.T2.bplus (R.T1.Namevec.length xs) in
          HigherPi (renames ctx xs ab2, modality, synth ctx dom, synth (append ctx xs ab2) cod)
      | InstHigherPi (n, doms, xs, cod) ->
          let (Bplus ab) = R.T2.bplus (R.T1.fwn_of_tel doms) in
          let doms2, ctx2 = tel ctx doms ab in
          let (Bplus ac2) = R.T2.bplus (R.T1.Namevec.length xs) in
          InstHigherPi (n, doms2, renames ctx2 xs ac2, check (append ctx2 xs ac2) cod)
      | App (fn, arg, impl) ->
          let arg =
            match arg.value with
            | Some x ->
                let arg = check ctx (locate_opt arg.loc x) in
                locate_opt arg.loc (Some arg.value)
            | None -> locate_opt arg.loc None in
          App (check ctx fn, arg, impl)
      | Asc (tm, ty) -> Asc (check ctx tm, check ctx ty)
      | AscLam (x, modality, dom, body) ->
          AscLam
            (locate_map (R.rename ctx) x, modality, check ctx dom, synth (R.snoc ctx x.value) body)
      | UU mode -> UU mode
      | Let { modality; tm; pattern; body } ->
          let (Resolve_let_pattern (pattern2, ctx2)) = let_pattern ctx pattern.value in
          Let
            {
              modality;
              tm = synth ctx tm;
              pattern = locate_opt pattern.loc pattern2;
              body = check ctx2 body;
            }
      | Letrec (tys, tms, body) ->
          let (Bplus ab) = R.T2.bplus (Vec.length tms) in
          let tys2, ctx2 = tel ctx tys ab in
          let tms2 = Vec.map (check ctx2) tms in
          Letrec (tys2, tms2, check ctx2 body)
      | Letonly (k, clauses, body) ->
          let (Letonly_clauses (clauses2, ctx2)) = letonly_clauses ctx clauses in
          Letonly (k, clauses2, synth ctx2 body)
      | Act (s, fa, tm) -> Act (s, fa, Option.map (check ctx) tm)
      | Match { tm; window; sort; branches; refutables = r; highers } ->
          let tm = synth ctx tm in
          let sort =
            match sort with
            | `Explicit ty -> `Explicit (check ctx ty)
            | `Nondep i -> `Nondep i
            | `Implicit -> `Implicit in
          let branches = Abwd.map (branch ctx) branches in
          let refutables = Option.map (refutables ctx) r in
          Match { tm; window; sort; branches; refutables; highers }
      | Split { tm; window; labels; xs; body; sort; highers } ->
          let sort =
            match sort with
            | `Explicit motive -> `Explicit (check ctx motive)
            | (`Implicit | `Nondep) as sort -> sort in
          let (Resolve_pv (xs2, ctx2)) = patternvars ctx xs.value in
          Split
            {
              tm = synth ctx tm;
              window;
              labels;
              xs = locate_opt xs.loc xs2;
              body = check ctx2 body;
              sort;
              highers;
            }
      | Fail e -> Fail e
      | ImplicitSApp (fn, apploc, arg) -> ImplicitSApp (synth ctx fn, apploc, synth ctx arg)
      | SFirst (tms, arg) ->
          SFirst
            ( List.map (fun (t, x, b) -> (t, (synth ctx (locate_opt tm.loc x)).value, b)) tms,
              Option.map (fun arg -> (synth ctx (locate_opt tm.loc arg)).value) arg )
      | Calc (first, rest) ->
          Calc
            ( synth ctx first,
              List.map
                (fun (y, xeqy) ->
                  (check ctx y, Option.map (fun (e, dir) -> (check ctx e, dir)) xeqy))
                rest ) in
    R.visit ctx (locate_opt tm.loc (R.T2.Synth newtm));
    locate_opt tm.loc newtm

  and check : type a1 a2. (a1, a2) R.scope -> a1 R.T1.check located -> a2 R.T2.check located =
   fun ctx tm ->
    let newtm : a2 R.T2.check =
      match tm.value with
      | Synth x -> Synth (synth ctx (locate_opt tm.loc x)).value
      | Lam { name; cube; implicit; dom; body } ->
          Lam
            {
              name = locate_map (R.rename ctx) name;
              cube;
              implicit;
              dom = Option.map (fun (mu, dom) -> (mu, Option.map (check ctx) dom)) dom;
              body = check (R.snoc ctx name.value) body;
            }
      | Struct (eta, fields) ->
          Struct
            ( eta,
              Bwd.map
                (fun (lbl, cube, ({ value; loc } : _ located)) ->
                  ( lbl,
                    cube,
                    locate_opt loc
                      (Option.map (fun x -> (check ctx (locate_opt loc x)).value) value) ))
                fields )
      | Constr (c, args) -> Constr (c, List.map (fun (tm, i) -> (check ctx tm, i)) args)
      | Numeral x -> Numeral x
      | Empty_co_match -> Empty_co_match
      | Data (constrs, hints) ->
          Data (Bwd.map (fun (c, dc) -> (c, locate_map (dataconstr ctx) dc)) constrs, hints)
      | Codata (fields, hints) ->
          Codata
            ( Bwd.map
                (fun (name, R.T1.Codatafield (x, lock, ty, fld)) ->
                  ( name,
                    R.T2.Codatafield
                      (R.rename ctx x, lock, Option.map (check ctx) ty, check (R.snoc ctx x) fld) ))
                fields,
              hints )
      | SelfRecord (fields, opaq, hints) ->
          SelfRecord
            ( Bwd.map
                (fun (name, R.T1.Codatafield (x, lock, ty, fld)) ->
                  ( name,
                    R.T2.Codatafield
                      (R.rename ctx x, lock, Option.map (check ctx) ty, check (R.snoc ctx x) fld) ))
                fields,
              opaq,
              hints )
      | Record (xs, fields, opaq, hints) ->
          let (Bplus ac2) = R.T2.bplus (R.T1.Namevec.length xs.value) in
          let xs2 = renames ctx xs.value ac2 in
          let ctx2 = append ctx xs.value ac2 in
          let (Bplus ad) = R.T2.bplus (R.T1.fwn_of_tel fields) in
          let fields2, _ = tel ctx2 fields ad in
          Record (locate_opt xs.loc xs2, fields2, opaq, hints)
      | Refute (args, sort) -> Refute (List.map (fun (tm, w) -> (synth ctx tm, w)) args, sort)
      | Hole { scope; loc; li; ri; stops; num } ->
          Hole { scope = R.rescope ctx scope; loc; li; ri; stops; num }
      | Realize x -> Realize (check ctx (locate_opt tm.loc x)).value
      | ImplicitApp (fn, src, args) ->
          ImplicitApp (synth ctx fn, src, List.map (fun (l, x) -> (l, check ctx x)) args)
      | Embed e -> (
          match R.embed ctx e with
          | Left x -> (check ctx (locate_opt tm.loc x)).value
          | Right x -> x)
      | First tms ->
          First (List.map (fun (t, x, b) -> (t, (check ctx (locate_opt tm.loc x)).value, b)) tms)
      | Oracle tm -> Oracle (check ctx tm)
      | Weaken (x, Eq) ->
          let (Pop (ctx, Eq)) = R.pop ctx in
          Weaken ((check ctx (locate_opt tm.loc x)).value, Eq) in
    let newtm = locate_opt tm.loc newtm in
    R.visit ctx newtm;
    newtm

  and branch : type a1 a2. (a1, a2) R.scope -> a1 R.T1.branch -> a2 R.T2.branch =
   fun ctx (Branch (xs, cubes, names, body)) ->
    let (Resolve_pv (xs2, ctx2)) = patternvars ctx xs.value in
    Branch (locate_opt xs.loc xs2, cubes, Option.map (R.rescope ctx2) names, check ctx2 body)

  (* Renaming the pattern variables of a match branch, unlike a Namevec, doesn't have a bplus supplied by the caller, since the extended context depends on how many of the arguments have explicit boundaries.  So we compute the renamed pattern variables and the extended scope together, with the extended index existential. *)
  and patternvars : type a1 a2 b ab1.
      (a1, a2) R.scope -> (a1, b, ab1) R.T1.Patternvars.t -> (a2, b, ab1) resolve_pv =
   fun ctx xs ->
    match xs with
    | [] -> Resolve_pv ([], ctx)
    | Cube x :: xs ->
        let x2 = R.rename ctx x in
        let (Resolve_pv (xs2, ctx2)) = patternvars (R.snoc ctx x) xs in
        Resolve_pv (Cube x2 :: xs2, ctx2)
    | Boundary ns :: xs ->
        let (Bplus ac) = R.T2.bplus (R.T1.Namevec.length ns) in
        let ns2 = renames ctx ns ac in
        let (Resolve_pv (xs2, ctx2)) = patternvars (append ctx ns ac) xs in
        Resolve_pv (Boundary ns2 :: xs2, ctx2)

  and dataconstr : type a1 a2. (a1, a2) R.scope -> a1 R.T1.dataconstr -> a2 R.T2.dataconstr =
   fun ctx (Dataconstr (args, body)) ->
    let (Bplus ab) = R.T2.bplus (R.T1.fwn_of_tel args) in
    let args2, ctx2 = tel ctx args ab in
    Dataconstr (args2, Option.map (check ctx2) body)

  and refutables : type a1 a2. (a1, a2) R.scope -> a1 R.T1.refutables -> a2 R.T2.refutables =
   fun ctx { refutables } ->
    let refutables : type b ab2.
        (a2, b, ab2) R.T2.bplus ->
        (ab2 R.T2.synth located * string located list located option) list =
     fun ab2 ->
      let (Bplus ab1) = R.T1.bplus (R.T2.bplus_right ab2) in
      let ctx2 = append ctx (R.T1.Namevec.none ab1) ab2 in
      List.map (fun (tm, window) -> (synth ctx2 tm, window)) (refutables ab1) in
    { refutables }

  (* Resolve the clauses of a let-only, returning also the scope of its body. *)
  and letonly_clauses : type a1 a2 e1.
      (a1, a2) R.scope -> (a1, e1) R.T1.letonly_clauses -> (a2, e1) resolve_letonly =
   fun ctx clauses ->
    match clauses with
    | No_clauses -> Letonly_clauses (No_clauses, R.empty ctx)
    | Clause (clauses, x, modality, ty, tm) ->
        let (Letonly_clauses (clauses2, bodyctx)) = letonly_clauses ctx clauses in
        Letonly_clauses
          ( Clause (clauses2, R.rename bodyctx x, modality, check bodyctx ty, check ctx tm),
            R.snoc bodyctx x )
    | Lock_clause (clauses, modality) ->
        let (Letonly_clauses (clauses2, bodyctx)) = letonly_clauses ctx clauses in
        Letonly_clauses (Lock_clause (clauses2, modality), bodyctx)
    | Key_clause (clauses, key) ->
        let (Letonly_clauses (clauses2, bodyctx)) = letonly_clauses ctx clauses in
        Letonly_clauses (Key_clause (clauses2, key), bodyctx)

  (* Resolve a tuple pattern, returning also the scope extended by its variables. *)
  and tuple_pattern : type a1 a2 b1.
      (a1, a2) R.scope -> (a1, b1) R.T1.tuple_pattern -> (a2, b1) resolve_tuple =
   fun ctx pat ->
    match pat with
    | Tuple_end -> Resolve_tuple (Tuple_end, ctx)
    | Tuple_component (lbl, comp, rest) ->
        let (Resolve_let_pattern (comp2, ctx2)) = let_pattern ctx comp in
        let (Resolve_tuple (rest2, ctx3)) = tuple_pattern ctx2 rest in
        Resolve_tuple (Tuple_component (lbl, comp2, rest2), ctx3)
    | Tuple_dot (lbl, loc, rest) ->
        let (Resolve_tuple (rest2, ctx2)) = tuple_pattern ctx rest in
        Resolve_tuple (Tuple_dot (lbl, loc, rest2), ctx2)

  and let_pattern : type a1 a2 b1.
      (a1, a2) R.scope -> (a1, b1) R.T1.let_pattern -> (a2, b1) resolve_let_pattern =
   fun ctx comp ->
    match comp with
    | Let_var x -> Resolve_let_pattern (Let_var (locate_map (R.rename ctx) x), R.snoc ctx x.value)
    | Let_blank loc -> Resolve_let_pattern (Let_blank loc, ctx)
    | Let_tuple pat ->
        let (Resolve_tuple (pat2, ctx2)) = tuple_pattern ctx pat.value in
        Resolve_let_pattern (Let_tuple (locate_opt pat.loc pat2), ctx2)

  and tel : type b a1 ab1 a2 ab2.
      (a1, a2) R.scope ->
      (a1, b, ab1) R.T1.tel ->
      (a2, b, ab2) R.T2.bplus ->
      (a2, b, ab2) R.T2.tel * (ab1, ab2) R.scope =
   fun ctx tele ab ->
    match tele with
    | Emp ->
        let Eq = R.T2.bplus_zero ab in
        (Emp, ctx)
    | Ext (x, modality, ty, rest) ->
        let ctx2 = R.snoc ctx x.value in
        let ab = R.T2.bplus_suc ab in
        let rest3, ctx3 = tel ctx2 rest ab in
        (Ext (locate_map (R.rename ctx) x, modality, check ctx ty, rest3), ctx3)
    | Same (x, rest) ->
        let ctx2 = R.snoc ctx x.value in
        let ab = R.T2.bplus_suc ab in
        let rest3, ctx3 = tel ctx2 rest ab in
        (Same (locate_map (R.rename ctx) x, rest3), ctx3)
end

(* Since the De Bruijn index version is the standard one, we include that here. *)
include Indexed

(* Some utility functions specialized to the Indexed case. *)

let rec namevec_of_vec : type a b ab.
    (a, b, ab) Fwn.bplus -> (string option, b) Vec.t -> (a, b, ab) Namevec.t =
 fun ab xs ->
  match (ab, xs) with
  | Zero, [] -> []
  | Suc ab, x :: xs -> locate_opt None x :: namevec_of_vec ab xs

(* We end with some useful lemmas. *)

(* Produces only explicit lambdas. *)
let rec lams : type a b ab.
    (a, b, ab) Indexed.bplus ->
    (string option located, b) Vec.t ->
    ab check located ->
    Asai.Range.t option ->
    a check located =
 fun ab xs tm loc ->
  match (ab, xs) with
  | Zero, [] -> tm
  | Suc ab, name :: xs ->
      {
        value =
          Lam
            {
              name;
              cube = locate_opt None `Normal;
              implicit = `Explicit;
              dom = None;
              body = lams ab xs tm loc;
            };
        loc;
      }

let rec bplus_of_tel : type a b c. (a, b, c) tel -> (a, b, c) Fwn.bplus = function
  | Emp -> Zero
  | Ext (_, _, _, tel) -> Suc (bplus_of_tel tel)
  | Same (_, tel) -> Suc (bplus_of_tel tel)
