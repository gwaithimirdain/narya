open Bwd
open Util
open Modal
open Tbwd
open Dim
open Tctx
include Variables
include Energy

(* A scope of zero-dimensional unmodal variables, such as the parameters of glue. *)
type ('mode, 'a) zero_param = ('a, ('mode id, D.zero) dim_entry) snoc

(* The scope of the parameters of glue: the types A and B, the correspondence R, and the eight components of its 1-1-ness. *)
type 'mode glue_scope =
  ( 'mode,
    ( 'mode,
      ( 'mode,
        ( 'mode,
          ( 'mode,
            ( 'mode,
              ( 'mode,
                ( 'mode,
                  ('mode, ('mode, ('mode, 'mode emp) zero_param) zero_param) zero_param )
                zero_param )
              zero_param )
            zero_param )
          zero_param )
        zero_param )
      zero_param )
    zero_param )
  zero_param

(* A witness that a scope consists of zero-dimensional unmodal variables, which we can compare to that of glue. *)
type (_, _) zero_params =
  | Zero_params : ('mode, 'mode emp) zero_params
  | Zero_param : ('mode, 'a) zero_params -> ('mode, ('mode, 'a) zero_param) zero_params

let rec compare_zero_params : type mode a b.
    (mode, a) zero_params -> (mode, b) zero_params -> (a, b) Eq.compare =
 fun x y ->
  match (x, y) with
  | Zero_params, Zero_params -> Eq
  | Zero_param x, Zero_param y -> (
      match compare_zero_params x y with
      | Eq -> Eq
      | Neq -> Neq)
  | Zero_params, Zero_param _ | Zero_param _, Zero_params -> Neq

let glue_params : type mode. (mode, mode glue_scope) zero_params =
  Zero_param
    (Zero_param
       (Zero_param
          (Zero_param
             (Zero_param
                (Zero_param
                   (Zero_param (Zero_param (Zero_param (Zero_param (Zero_param Zero_params))))))))))

type (_, _, _, _) is_glue = Glue : ('mode, Hott.dim, 'mode glue_scope, has_eta) is_glue

(* ******************** Tuple binders ******************** *)

(* The pattern of a let-binding is either a variable, perhaps anonymous, or a tuple pattern. *)
type (_, _, _, _, _) let_pattern =
  | Bind_var :
      (* The bound variable is a [string option] for consistency with other places, even though in practice it can never be [None] because a placeholder is parsed as a blank, which doesn't extend the context at all.  *)
      string option
      -> ('dom, 'modality, 'mode, 'a, ('a, ('modality, D.zero) dim_entry) snoc) let_pattern
  | Bind_blank : ('dom, 'modality, 'mode, 'a, 'a) let_pattern
  | Bind_tuple :
      ('dom, 'modality, 'mode, 'a, 'b) tuple_pattern
      -> ('dom, 'modality, 'mode, 'a, 'b) let_pattern

(* A tuple pattern is a list of fields, each of which has components that are patterns as above: either variables or nested tuples. *)
and (_, _, _, _, _) tuple_pattern =
  | Bind_end : ('dom, 'modality, 'mode, 'a, 'a) tuple_pattern
  (* As for a component of a tuple, the component for a modal field with adjunction F ⊣ G lives behind a further lock by G, so it is annotated by the composite of the modality of the whole value with G. *)
  | Bind_field : {
      (* Whether the user labeled the component, stored only for display.  The label itself is the name of the field. *)
      label : [ `Labeled | `Unlabeled ];
      adj : ('dom, 'f, 'g, 'gdom) Modalcell.adjunction;
      (* The field that the component is bound to, or `Failed if something failed in checking this component, in which case it is bound to a failed value.  A failed component remembers the label the user wrote, if any, for display (and its label flag is then irrelevant), since it may not be the name of any field of the record type. *)
      field : [ `Field of D.zero Field.t | `Failed of string option ];
      dim : 'n D.t;
      comp : ('gdom, 'g, 'dom, 'modality, 'mode, 'gmodality) Modality.comp;
      component : ('gdom, 'gmodality, 'mode, 'a, 'b) let_pattern;
      rest : ('dom, 'modality, 'mode, 'b, 'c) tuple_pattern;
    }
      -> ('dom, 'modality, 'mode, 'a, 'c) tuple_pattern

(* ******************** Raisings ******************** *)

(* A plusmap ('r, 'b, 'rb, 'mode) says that the context 'rb is obtained from 'b by adding the dimension 'r on the left of every variable.  Constructors of datatypes, and branches of matches, live in such a context, but in the vast majority of cases 'r is zero, and in that case we want to know without any computation that the context hasn't changed at all. *)
type (_, _, _, _) raising =
  | Unraised : (D.zero, 'b, 'b, 'mode) raising
  | Raised : ('r, 'b, 'rb, 'mode) plusmap -> ('r, 'b, 'rb, 'mode) raising

(* ******************** Typechecked terms ******************** *)

(* Typechecked, but unevaluated, terms.  Uses De Bruijn indices that are intrinsically well-scoped by Tctxs, but are no longer separated into synthesizing and checking; hence without type ascriptions.  Note that extending a Tctx by a dimension 'k means adding a whole cube of new variables, which are indexed by the position of that dimension together with a strict face of it.  (At user-level, those variables may all be accessed as faces of one "cube variable", or they may have independent names, but internally there is no difference.)

   Incorporates information appropriate to the internal syntax that is constructed during typechecking, e.g. applications and abstractions are grouped by a dimension, since this can be inferred during typechecking, from the synthesized type of a function being applied and from the pi-type the lambda is being checked against, respectively.  Similarly, we have instantiations of higher-dimensional types obtained by applying them to a tube of boundary terms. *)

module rec Term : sig
  module CodFam : sig
    type (_, _) t =
      | Cod :
          ('dom, 'modality, 'mode, 'k, 'n) Modality.filter_dim
          * ('mode, ('a, ('modality, 'k) dim_entry) snoc, kinetic) Term.term
          -> ('n, 'dom * 'modality * 'mode * 'a) t
  end

  module CodCube : module type of Cube (CodFam)

  module PlusFam : sig
    type (_, _) some =
      | PlusFam :
          (('r, 'b, 'rb, 'mode) plusmap * ('mode, 'rb, potential) Term.term)
          -> ('r, 'mode * 'b) some

    type ('s, 'r, 'mb) t = ('r, 'mb) some option
  end

  module PlusPbijmap : module type of Pbijmap (PlusFam)

  module FieldtypeFam : sig
    type (_, _, _) t =
      | Fieldtype :
          ('r, 'b, 'rb, 'mode) plusmap * ('mode, 'rb, kinetic) Term.term
          -> ('s, 'r, 'mode * 'b) t
  end

  module FieldtypePbijmap : module type of Pbijmap (FieldtypeFam)

  module ConstrtypeFam : sig
    type (_, _, _) t =
      | Constrtype :
          ('r, 'b, 'rb, 'mode) raising * ('mode, 'rb, kinetic) Term.term
          -> ('s, 'r, 'mode * 'b) t
  end

  module ConstrtypePbijmap : module type of Pbijmap (ConstrtypeFam)

  module BranchFam : sig
    type (_, _, _) t =
      | Branch : {
          raising : ('r, 'a, 'ra, 'mode) raising;
          annotate : ('s, 'mode, 'annotations, 'mode, 'mode, 'b, 'mode) MatchAnnotate.fwd_t;
          comp : ('mode, 'b, 'mode, 'ra, unit, 'ab) Tctx.bcomp;
          perm : ('c, 'ab) permute;
          tm : ('mode, 'c, potential) Term.term;
        }
          -> ('s, 'r, 'mode * 'a) t
      | Failed_branch : ('s, 'r, 'mode * 'a) t
      | Unchecked_branch : ('s, 'r, 'mode * 'a) t
  end

  module BranchPbijmap : module type of Pbijmap (BranchFam)

  module Codatafield : sig
    type (_, _, _, _, _, _, _, _, _) data =
      | Lower :
          ('gmode, ('ag, ('f, 'n) dim_entry) snoc, kinetic) Term.term
          -> (D.zero, 'mode, 'f, 'gmode, 'a, 'ag, 'm, 'n, 'et) data
      | Higher :
          ('gmode, 'd, 'ag) Term.termctx
          * ('m, 'i, 'gmode * ('ag, ('f, 'm) dim_entry) snoc) FieldtypePbijmap.t
          -> ('i, 'mode, 'f, 'gmode, 'a, 'ag, 'm, 'm, no_eta) data

    type (_, _) t =
      | Codatafield :
          string option
          * ('mode, 'f, 'g, 'gmode) Modalcell.adjunction
          * ('a, 'mode, 'g, 'gmode, 'ag) plus_lock
          * ('i, 'mode, 'f, 'gmode, 'a, 'ag, 'm, 'n, 'et) data
          -> ('i, 'mode * 'a * 'm * 'n * 'et) t
  end

  module CodatafieldAbwd : module type of Field.Abwd (Codatafield)

  module Structfield : sig
    type (_, _) t =
      | Lower :
          ('mode, 'f, 'g, 'gmode) Modalcell.adjunction
          * ('a, 'mode, 'g, 'gmode, 'ag) plus_lock
          * ('gmode, 'ag, 's) Term.term
          * [ `Labeled | `Unlabeled ]
          -> (D.zero, 'mode * ('n * 'a * 's * 'et)) t
      | Higher :
          ('mode, 'f, 'g, 'gmode) Modalcell.adjunction
          * ('a, 'mode, 'g, 'gmode, 'ag) plus_lock
          * ('n, 'i, 'gmode * 'ag) PlusPbijmap.t
          -> ('i, 'mode * ('n * 'a * potential * no_eta)) t
      | LazyHigher :
          ('mode, 'f, 'g, 'gmode) Modalcell.adjunction
          * ('a, 'mode, 'g, 'gmode, 'ag) plus_lock
          * ('n, 'i, 'gmode * 'ag) PlusPbijmap.t Lazy.t
          -> ('i, 'mode * ('n * 'a * potential * no_eta)) t
  end

  module StructfieldAbwd : module type of Field.Abwd (Structfield)

  type (_, _, _, _) modal_term =
    | Modal :
        ('dom, 'modality, 'mode) Modality.t
        * ('a, 'mode, 'modality, 'dom, 'am) plus_lock
        * ('dom, 'am, 's) Term.term
        -> ('mode, 'modality, 'a, 's) modal_term

  type (_, _, _, _, _, _) modal_term_cube =
    | Modal :
        ('dom, 'modality, 'mode) Modality.t
        * ('a, 'mode, 'modality, 'dom, 'am) plus_lock
        * ('n, ('dom, 'am, 's) Term.term) CubeOf.t
        -> ('n, 'dom, 'modality, 'mode, 'a, 's) modal_term_cube

  type (_, _, _, _) any_modal_term_cube =
    | Modal :
        ('dom, 'modality, 'mode, 'k, 'n) Modality.filter_dim
        * ('a, 'mode, 'modality, 'dom, 'am) plus_lock
        * ('k, ('dom, 'am, 's) Term.term) CubeOf.t
        -> ('n, 'mode, 'a, 's) any_modal_term_cube

  type (_, _, _) term =
    | Var : ('mode, 'a) index -> ('mode, 'a, kinetic) term
    | Const : Constant.t -> ('mode, 'a, kinetic) term
    | Meta : ('mode, 'x, 'b, 'l) Meta.t * 's energy -> ('mode, 'b, 's) term
    | Field :
        's energy * ('mode, 'f, 'a, 's) modal_term * 'i Field.t * ('n, 't, 'i) insertion
        -> ('mode, 'a, 's) term
    | UU : 'mode Mode.t * 'n D.t -> ('mode, 'a, kinetic) term
    | Inst :
        's energy * ('mode, 'a, 's) term * ('m, 'n, 'mn, ('mode, 'a, kinetic) term) TubeOf.t
        -> ('mode, 'a, 's) term
    | Pi : ('k, 'n, 'dom, 'modality, 'mode, 'a) pi_args -> ('mode, 'a, kinetic) term
    | App :
        's energy
        * ('mode, 'a, 's) term
        * 'm D.t
        * ('dom, 'modality, 'mode, 'n, 'm) Modality.filter_dim
        * ('n, 'dom, 'modality, 'mode, 'a, kinetic) modal_term_cube
        -> ('mode, 'a, 's) term
    | Constr :
        Constr.t * ('n, 's, 'i) insertion * ('s, 'mode, 'a, kinetic) any_modal_term_cube list
        -> ('mode, 'a, kinetic) term
    | Act :
        's energy
        * ('mode, 'a, 's) term
        * ('m, 'n) deg
        * ([ `Type | `Function | `Other ] * [ `Canonical | `Other ])
        -> ('mode, 'a, 's) term
    | Key : {
        tm : ('mode, 'am, 's) term;
        cell : ('mode, 'mu, 'nu, 'cod) Modalcell.t;
        plus_tgt : ('a, 'cod, 'nu, 'mode, 'ac) plus_with_locks;
        plus_src : ('a, 'cod, 'mu, 'mode, 'am) plus_lock;
      }
        -> ('mode, 'ac, 's) term
    | Let : {
        modality : ('dom, 'modality, 'mode) Modality.t;
        plus_lock : ('a, 'mode, 'modality, 'dom, 'am) plus_lock;
        tm : ('dom, 'am, kinetic) term;
        binder : ('dom, 'modality, 'mode, 'a, 'b) let_pattern;
        body : ('mode, 'b, 's) term;
      }
        -> ('mode, 'a, 's) term
    | Letonly : {
        termctx : ('mode, 'c, 'b) termctx;
        env : ('mode, 'a, 'k, 'b) env;
        tm : ('mode, 'b, 's) term;
        ty : ('mode, 'b, kinetic) term;
        abbreviable : bool;
      }
        -> ('mode, 'a, 's) term
    | Stuck_meta :
        ('hmode, 'x, 'b, 's) Meta.t * ('mode, 'a, potential) term
        -> ('mode, 'a, kinetic) term
    | Lam :
        'k variables
        * 'n D.t
        * ('dom, 'modality, 'mode, 'k, 'n) Modality.filter_dim
        * ('mode, ('a, ('modality, 'k) dim_entry) snoc, 's) Term.term
        -> ('mode, 'a, 's) term
    | Struct : ('mode, 'n, 'a, 's, 'et) struct_args -> ('mode, 'a, 's) term
    | Match : {
        window : ('dom, 'window, 'mode) Modality.t;
        plus_lock : ('a, 'mode, 'window, 'dom, 'aw) plus_lock;
        tm : ('dom, 'aw, kinetic) term;
        dim : 'n D.t;
        motive : ('mode, 'a) match_motive;
        branches : ('mode, 'a, 'n) branches Constr.Map.t;
        display : (('mode, 'c, 'a) termctx * ('mode, 'a, kinetic) term) option;
      }
        -> ('mode, 'a, potential) term
    | Split : {
        window : ('dom, 'window, 'mode) Modality.t;
        plus_lock : ('a, 'mode, 'window, 'dom, 'aw) plus_lock;
        tm : ('dom, 'aw, kinetic) term;
        dim : 'n D.t;
        boundary : ('dom, 'window, 'aw, 'a, 'a2) split_boundary;
        annotate : ('mode, 'annotations, 'mode, 'mode, 'b, 'mode) SplitAnnotate.fwd_t;
        comp : ('mode, 'b, 'mode, 'a2, unit, 'ab) Tctx.bcomp;
        perm : ('c, 'ab) permute;
        body : ('mode, 'c, potential) term;
        motive : ('mode, 'a, kinetic) term option;
      }
        -> ('mode, 'a, potential) term
    | Realize : ('mode, 'a, kinetic) term -> ('mode, 'a, potential) term
    | Canonical : ('mode, 'a) canonical -> ('mode, 'a, potential) term
    | Unshift :
        'n D.t * ('n, 'b, 'nb, 'mode) plusmap * ('mode, 'nb, 's) term
        -> ('mode, 'b, 's) term
    | Unact : ('m, 'n) op * ('mode, 'b, 's) term -> ('mode, 'b, 's) term
    | Shift : 'n D.t * ('n, 'b, 'nb, 'mode) plusmap * ('mode, 'b, 's) term -> ('mode, 'nb, 's) term
    | Failed : 's energy -> ('mode, 'a, 's) term
    | Overflow : ('mode, 'a, 's) term

  and ('k, 'n, 'dom, 'modality, 'mode, 'a) pi_args = {
    x : 'k variables;
    filter : ('dom, 'modality, 'mode, 'k, 'n) Modality.filter_dim;
    doms : ('k, 'dom, 'modality, 'mode, 'a, kinetic) modal_term_cube;
    cods : ('n, 'dom * 'modality * 'mode * 'a) CodCube.t;
  }

  and ('mode, 'n, 'a, 's, 'et) struct_args = {
    dim : 'n D.t;
    fields : ('mode * ('n * 'a * 's * 'et)) StructfieldAbwd.t;
    eta : ('s, 'et) eta;
    energy : 's energy;
  }

  and ('mode, 'a) match_motive = [ `Explicit of ('mode, 'a, kinetic) term | `Implicit | `Nondep ]

  and (_, _, _, _, _) split_boundary =
    | No_boundary : ('dom, 'window, 'aw, 'a, 'a) split_boundary
    | Boundary : {
        name : string option;
        tms : ('mn, ('dom, 'aw, kinetic) term option) CubeOf.t;
      }
        -> ('dom, 'window, 'aw, 'a, ('a, ('window, 'mn) dim_entry) snoc) split_boundary

  (* All the branches of a match for one constructor, of intrinsic dimension 'i: one for each partial bijection from the dimension 'n of the match to 'i. *)
  and (_, _, _) branches =
    | Branches : ('n, 'i, 'mode * 'a) BranchPbijmap.t -> ('mode, 'a, 'n) branches

  (* The type of a constructor of intrinsic dimension 'i, for a datatype of evaluation dimension 'm: one instance for each partial bijection from 'm to 'i.  Typechecking always produces a datatype of evaluation dimension zero, which has exactly one instance: the function-type written by the user, in the context degenerated by all of 'i. *)
  and (_, _, _) dataconstr =
    | Dataconstr : ('m, 'i, 'mode * 'a) ConstrtypePbijmap.t -> ('mode, 'a, 'm) dataconstr

  and (_, _) canonical =
    | Data : {
        indices : 'i Fwn.t;
        evaldim : 'm D.t;
        constrs : (Constr.t, ('mode, 'a, 'm) dataconstr) Abwd.t;
        recursive : Positivity.recursion;
        hints : hints;
        tyfam : ('mode, 'a, kinetic) term;
      }
        -> ('mode, 'a) canonical
    | Codata : ('mode, 'm, 'n, 'mn, 'a, 'nh, 'ha, 'et) codata_args -> ('mode, 'a) canonical

  and ('mode, 'm, 'n, 'mn, 'a, 'nh, 'ha, 'et) codata_args = {
    eta : (potential, 'et) eta;
    opacity : opacity;
    hints : hints;
    evaldim : 'm D.t;
    dim : 'n D.t;
    plusdim : ('m, 'n, 'mn) D.plus;
    fields : ('mode * 'a * 'm * 'mn * 'et) CodatafieldAbwd.t;
    fibrancy : ('mode, 'm, 'n, 'n, 'nh, 'a, 'ha, 'et) codata_fibrancy option;
    is_glue : ('mode, 'n, 'a, 'et) is_glue option;
  }

  and ('mode, 'm, 'g, 'n, 'nh, 'b, 'hb, 'et) codata_fibrancy = {
    evaldim : ('m, D.zero) Eq.t;
    glue : 'g D.t;
    dim : 'n D.t;
    length : ('mode, 'b) Tctx.t;
    plusmap : (Hott.dim, 'b, 'hb, 'mode) plusmap;
    eta : (potential, 'et) eta;
    ty : ('mode, 'b, kinetic) term;
    dimh : (Hott.dim, 'n, 'nh) D.plus;
    trr :
      ('mode * ('n * ('hb, ('mode id, D.zero) dim_entry) snoc * potential * 'et)) StructfieldAbwd.t;
    trl :
      ('mode * ('n * ('hb, ('mode id, D.zero) dim_entry) snoc * potential * 'et)) StructfieldAbwd.t;
    liftr :
      ('mode * ('nh * ('hb, ('mode id, D.zero) dim_entry) snoc * potential * 'et)) StructfieldAbwd.t;
    liftl :
      ('mode * ('nh * ('hb, ('mode id, D.zero) dim_entry) snoc * potential * 'et)) StructfieldAbwd.t;
  }

  and (_, _, _, _) env =
    | Emp : 'mode Mode.t * 'n D.t -> ('mode, 'a, 'n, 'mode emp) env
    | Ext : {
        env : ('mode, 'a, 'n, 'b) env;
        filter : ('dom, 'modality, 'mode, 'm, 'n) Modality.filter_dim;
        plus : ('m, 'k, 'mk) D.plus;
        values : ('mk, 'dom, 'modality, 'mode, 'a, kinetic) modal_term_cube;
      }
        -> ('mode, 'a, 'n, ('b, ('modality, 'k) dim_entry) snoc) env
    | Lock : {
        env : ('cod, 'a, 'n, 'b) env;
        gen : ('mode, 'g, 'cod) Modality.gen;
        plus_tgt : ('a, 'cod, ('cod Modality.id, 'g) snoc, 'mode, 'ac) plus_with_locks;
      }
        -> ('mode, 'ac, 'n, ('b, 'g lock_entry) snoc) env
    | Prekey : {
        env : ('mode, 'asrc, 'n, 'b) env;
        cell : ('mode, 'pmu, 'pnu, 'pcod) Modalcell.t;
        plus_src : ('a, 'pcod, 'pmu, 'mode, 'asrc) plus_lock;
        plus_tgt : ('a, 'pcod, 'pnu, 'mode, 'atgt) plus_with_locks;
      }
        -> ('mode, 'atgt, 'n, 'b) env

  and ('mode, 'b) binding =
    | Known of { ty : ('mode, 'b, kinetic) term; tm : ('mode, 'b, kinetic) term option }
    | Missing of Reporter.Code.t

  and (_, _) has_fields =
    | No_fields : ('m, N.zero) has_fields
    | Has_fields : (D.zero, 'f2) has_fields

  and ('dom, 'modality, 'mode, 'f, 'n, 'b, 'bb, 'bm) entry = {
    plus_lock : ('bb, 'mode, 'modality, 'dom, 'bm) plus_lock;
    bindings : ('n, ('dom, 'bm) binding) CubeOf.t;
    vis : ('dom, 'modality, 'mode, 'bb, 'bm, 'f, 'n) visibility;
    vars : ('modality, 'n, 'b, 'bb) vars;
  }

  and (_, _, _, _, _, _, _) visibility =
    | Vis :
        ( 'dom,
          'modality,
          'mode,
          'b,
          'bm,
          'm,
          'n,
          'mn,
          'f1,
          'f2,
          'f,
          ('dom, 'bm, kinetic) term )
        vis_data
        -> ('dom, 'modality, 'mode, 'b, 'bm, 'f, 'mn) visibility
    | Invis : {
        hints : hints;
        name : string option;
      }
        -> ('dom, 'modality, 'mode, 'b, 'bm, N.zero, 'n) visibility

  and ('dom, 'modality, 'mode, 'b, 'bm, 'm, 'n, 'mn, 'f1, 'f2, 'f, 'fldty) vis_data = {
    dim : 'm D.t;
    plusdim : ('m, 'n, 'mn) D.plus;
    names : (N.zero, 'n, binder_name, 'f1) NICubeOf.t;
    hasfields : ('m, 'f2) has_fields;
    fields : (D.zero Field.t * string * 'fldty, 'f2) Bwv.t;
    fplus : ('f1, 'f2, 'f) N.plus;
  }

  and (_, _, _) ordered_termctx =
    | Emp : 'mode Mode.t -> ('mode, N.zero, (unit id, 'mode proj) suc) ordered_termctx
    | Ext :
        ('mode, 'a, 'b) ordered_termctx
        * ('dom, 'modality, 'mode, 'x, 'n, 'b, 'bb, 'bm) entry
        * ('a, 'x, 'ax) N.plus
        -> ('mode, 'ax, 'bb) ordered_termctx
    | Lock :
        ('cod, 'a, 'b) ordered_termctx * ('dom, 'modality, 'cod) Modality.gen
        -> ('dom, 'a, ('b, 'modality lock_entry) snoc) ordered_termctx
    | Weaken :
        ('mode, 'a, 'b) ordered_termctx * Reporter.Code.t
        -> ('mode, 'a N.suc, 'b) ordered_termctx

  and ('mode, 'a, 'b) termctx =
    | Permute : ('a, 'i) N.permute * ('mode, 'i, 'b) ordered_termctx -> ('mode, 'a, 'b) termctx
end = struct
  (* The codomain of a higher-dimensional pi-type is a cube of terms with bound variables whose number varies with the face of the cube.  We can enforce this with a parametrized instance of Cube, but it has to be defined recursively with term using a recursive module (like BindCube in Value; see there for more commentary).  Since term has three type parameters ('mode, 'a, 's) but Cube requires a Fam2 with two parameters, we pack 'mode * 'a into the second parameter of CodFam using a GADT constructor. *)
  module CodFam = struct
    type ('k, _) t =
      | Cod :
          ('dom, 'modality, 'mode, 'k, 'n) Modality.filter_dim
          * ('mode, ('a, ('modality, 'k) dim_entry) snoc, kinetic) Term.term
          -> ('n, 'dom * 'modality * 'mode * 'a) t
  end

  module CodCube = Cube (CodFam)

  (* A Pbijmap is a total map, storing exactly one element for every partial bijection.  Here we wrap the result types in an option so that it becomes a partial map.  We do this mainly to handle incremental checking: when only some of the instances have been successfully typechecked, we insert only those into the pbijmap while checking later ones. *)
  module PlusFam = struct
    type (_, _) some =
      | PlusFam :
          (('r, 'b, 'rb, 'mode) plusmap * ('mode, 'rb, potential) Term.term)
          -> ('r, 'mode * 'b) some

    type ('s, 'r, 'mb) t = ('r, 'mb) some option
  end

  module PlusPbijmap = Pbijmap (PlusFam)

  (* One instance of the type of a higher codata field: a term in the context degenerated by the instance's remaining dimensions, together with the plus-map witnessing that degeneration.  (Compare PlusFam, which is the same thing for the *components* of a comatch, which are potential rather than kinetic and may be missing.) *)
  module FieldtypeFam = struct
    type (_, _, _) t =
      | Fieldtype :
          ('r, 'b, 'rb, 'mode) plusmap * ('mode, 'rb, kinetic) Term.term
          -> ('s, 'r, 'mode * 'b) t
  end

  module FieldtypePbijmap = Pbijmap (FieldtypeFam)

  (* One instance of the type of a constructor of a datatype: its full function-type, in the context degenerated by the instance's remaining dimensions.  (Compare FieldtypeFam.) *)
  module ConstrtypeFam = struct
    type (_, _, _) t =
      | Constrtype :
          ('r, 'b, 'rb, 'mode) raising * ('mode, 'rb, kinetic) Term.term
          -> ('s, 'r, 'mode * 'b) t
  end

  module ConstrtypePbijmap = Pbijmap (ConstrtypeFam)

  (* A branch of a match binds a number of new variables.  If the constructor it is for is higher-dimensional, then there is one branch for each partial bijection from the dimension of the match to the intrinsic dimension of the constructor, and the branch lives in the context degenerated by the remaining dimensions 'r of that partial bijection, while the new variables are cubes of its result dimension 's.  For an ordinary constructor, 'r is zero and 's is the dimension of the match. *)
  module BranchFam = struct
    type (_, _, _) t =
      | Branch : {
          raising : ('r, 'a, 'ra, 'mode) raising;
          (* The annotations must be those given to the constructor arguments, postcomposed by the window modality *)
          annotate : ('s, 'mode, 'annotations, 'mode, 'mode, 'b, 'mode) MatchAnnotate.fwd_t;
          comp : ('mode, 'b, 'mode, 'ra, unit, 'ab) Tctx.bcomp;
          perm : ('c, 'ab) permute;
          tm : ('mode, 'c, potential) Term.term;
        }
          -> ('s, 'r, 'mode * 'a) t
      (* A branch that the user wrote but that failed to typecheck, or that the user omitted but failed to be refutable, or whose constructor itself failed to typecheck.  The error has already been reported (as mortal), so the whole command will fail; but other parts of it can still be checked, and if they evaluate the match at this constructor, they fail silently.  We can't just use a Branch whose body is a Failed term, because the other data of a Branch (annotate, comp, perm) describe how the pattern variables extend the context, and these are computed from the constructor's type, which may be unavailable (e.g. if the constructor itself failed, its arity is unknown). *)
      | Failed_branch : ('s, 'r, 'mode * 'a) t
      (* A branch that hasn't been checked yet.  This appears only in the partial matches that are hypothesized while checking later branches; a match that would reduce to it is stuck. *)
      | Unchecked_branch : ('s, 'r, 'mode * 'a) t
  end

  module BranchPbijmap = Pbijmap (BranchFam)

  module Codatafield = struct
    (* A codata field is parametrized by an adjunction in the mode 2-category.  Its type is a term in the context locked by the right adjoint and then extended by the self variable annotated by the left adjoint, hence lives at the right adjoint's source mode.  (By the adjunction, this is equivalent to extending by an identity-annotated self variable and then locking by the right adjoint: a key from the self variable's annotation to the locks to its right is 1 ⇒ g·ν in the latter presentation and f ⇒ ν in the former, and these are interderivable using the unit and counit.  We use this presentation since it is the one from Multimodal Adjoint Type Theory.)  Ordinary non-modal fields are the special case of the identity adjunction, where the lock is trivial and the annotation is the identity.

       The family is indexed by two dimensions of the codatatype: its evaluation dimension 'm, and the dimension 'n of the self variable, which is the evaluation dimension plus the intrinsic (Gel) dimension.  A codatatype produced by typechecking has evaluation dimension zero, so that its self variable has just the intrinsic dimension; the general case arises from the readback of a codatatype *value*, which is displayed by "about" (see codata_args).

       A higher field of intrinsic dimension i has one type per instance, i.e. per partial bijection between the codatatype's evaluation dimension and i, so its types are stored in a pbijmap.  The instance at a partial bijection with 'r remaining dimensions has its type in the locked and self-extended context degenerated by those 'r dimensions (which is what the plus-map in FieldtypeFam records), since that is where such an instance is checked.  In particular, when the evaluation dimension is zero there is exactly one instance, with all i dimensions remaining: the declaration form "x .fld.e… : A", whose type is checked in the context degenerated by the whole of i, so that its self variable is an i-dimensional cube.  Since the self variable is added before the degeneration, its dimension there is exactly i.

       A codatatype with a higher field must have intrinsic dimension zero (Gel-like codatatypes can't have higher fields), which is why the two dimensions coincide in Higher: the self variable and the instances are indexed by the same dimension.  This is necessary to ensure statically when evaluating a typechecked field, where we know that the evaluation dimension is zero, that the Gel-dimension is also zero.  In the lower-dimensional case, we don't ensure here that n is m plus anything because we don't need it. *)

    type (_, _, _, _, _, _, _, _, _) data =
      | Lower :
          ('gmode, ('ag, ('f, 'n) dim_entry) snoc, kinetic) Term.term
          -> (D.zero, 'mode, 'f, 'gmode, 'a, 'ag, 'm, 'n, 'et) data
      | Higher :
          (* The context that the field's type closure is evaluated over, as a termctx, needed to eval-readback that environment when degenerating it to check the field at a nontrivial partial bijection.  Note this is the *locked* context, without the self variable: the self variable is supplied to the field type after the degeneration, not carried through it inside the environment. *)
          ('gmode, 'd, 'ag) Term.termctx
          * ('m, 'i, 'gmode * ('ag, ('f, 'm) dim_entry) snoc) FieldtypePbijmap.t
          -> ('i, 'mode, 'f, 'gmode, 'a, 'ag, 'm, 'm, no_eta) data

    type (_, _) t =
      | Codatafield :
          string option
          * ('mode, 'f, 'g, 'gmode) Modalcell.adjunction
          * ('a, 'mode, 'g, 'gmode, 'ag) plus_lock
          * ('i, 'mode, 'f, 'gmode, 'a, 'ag, 'm, 'n, 'et) data
          -> ('i, 'mode * 'a * 'm * 'n * 'et) t
  end

  module CodatafieldAbwd = Field.Abwd (Codatafield)

  module Structfield = struct
    (* Lazy fields are not allowed in ordinary terms, because a term is supposed to be a completed data object that can be, for instance, serialized to a file and reloaded.  But when we use this to store fibrancy fields, which are recomputed on evaluation and are corecursively infinite, we have to allow laziness.  *)
    type (_, _) t =
      (* Like a codata field, a lower struct field is parametrized by an adjunction: the supplied term lives behind a lock by the right adjoint.  Ordinary non-modal fields use the identity adjunction. *)
      | Lower :
          ('mode, 'f, 'g, 'gmode) Modalcell.adjunction
          * ('a, 'mode, 'g, 'gmode, 'ag) plus_lock
          * ('gmode, 'ag, 's) Term.term
          * [ `Labeled | `Unlabeled ]
          -> (D.zero, 'mode * ('n * 'a * 's * 'et)) t
      | Higher :
          ('mode, 'f, 'g, 'gmode) Modalcell.adjunction
          * ('a, 'mode, 'g, 'gmode, 'ag) plus_lock
          * ('n, 'i, 'gmode * 'ag) PlusPbijmap.t
          -> ('i, 'mode * ('n * 'a * potential * no_eta)) t
      | LazyHigher :
          ('mode, 'f, 'g, 'gmode) Modalcell.adjunction
          * ('a, 'mode, 'g, 'gmode, 'ag) plus_lock
          * ('n, 'i, 'gmode * 'ag) PlusPbijmap.t Lazy.t
          -> ('i, 'mode * ('n * 'a * potential * no_eta)) t
  end

  module StructfieldAbwd = Field.Abwd (Structfield)

  (* A modal term is a term in a context extended by a lock on a given modality. *)
  type (_, _, _, _) modal_term =
    | Modal :
        ('dom, 'modality, 'mode) Modality.t
        * ('a, 'mode, 'modality, 'dom, 'am) plus_lock
        * ('dom, 'am, 's) Term.term
        -> ('mode, 'modality, 'a, 's) modal_term

  (* A modal term cube is a cube of terms in a context extended by a lock by a given modality. *)
  type (_, _, _, _, _, _) modal_term_cube =
    | Modal :
        ('dom, 'modality, 'mode) Modality.t
        * ('a, 'mode, 'modality, 'dom, 'am) plus_lock
        * ('n, ('dom, 'am, 's) Term.term) CubeOf.t
        -> ('n, 'dom, 'modality, 'mode, 'a, 's) modal_term_cube

  (* Similarly, but when we don't know what the modality might be, and the filtering is included. *)
  type (_, _, _, _) any_modal_term_cube =
    | Modal :
        ('dom, 'modality, 'mode, 'k, 'n) Modality.filter_dim
        * ('a, 'mode, 'modality, 'dom, 'am) plus_lock
        * ('k, ('dom, 'am, 's) Term.term) CubeOf.t
        -> ('n, 'mode, 'a, 's) any_modal_term_cube

  type (_, _, _) term =
    (* Most term-formers only appear in kinetic (ordinary) terms. *)
    | Var : ('mode, 'a) index -> ('mode, 'a, kinetic) term
    | Const : Constant.t -> ('mode, 'a, kinetic) term
    (* A metavariable lives in its own context.  When one arises by readback from a value metavariable whose environment is not the identity, it is wrapped in a let-only that binds the variables of its context. *)
    | Meta : ('mode, 'x, 'b, 'l) Meta.t * 's energy -> ('mode, 'b, 's) term
    (* A field projection.  For a modal field, the term being projected lives behind a lock by the left adjoint of the field's adjunction; for ordinary fields that modality is the identity. *)
    | Field :
        's energy * ('mode, 'f, 'a, 's) modal_term * 'i Field.t * ('n, 't, 'i) insertion
        -> ('mode, 'a, 's) term
    | UU : 'mode Mode.t * 'n D.t -> ('mode, 'a, kinetic) term
    (* Normally an instantiation can only be kinetic, but we permit potential ones to be the values of display-only readback of instantiated canonicals. *)
    | Inst :
        's energy * ('mode, 'a, 's) term * ('m, 'n, 'mn, ('mode, 'a, kinetic) term) TubeOf.t
        -> ('mode, 'a, 's) term
    | Pi : ('k, 'n, 'dom, 'modality, 'mode, 'a) pi_args -> ('mode, 'a, kinetic) term
    (* Normally an application can only be kinetic, but we permit potential ones to be the values of display-only readback of indexed datatypes applied to their indices. *)
    | App :
        's energy
        * ('mode, 'a, 's) term
        * 'm D.t
        * ('dom, 'modality, 'mode, 'n, 'm) Modality.filter_dim
        * ('n, 'dom, 'modality, 'mode, 'a, kinetic) modal_term_cube
        -> ('mode, 'a, 's) term
    | Constr :
        Constr.t * ('n, 's, 'i) insertion * ('s, 'mode, 'a, kinetic) any_modal_term_cube list
        -> ('mode, 'a, kinetic) term
    | Act :
        's energy
        * ('mode, 'a, 's) term
        * ('m, 'n) deg
        * ([ `Type | `Function | `Other ] * [ `Canonical | `Other ])
        -> ('mode, 'a, 's) term
    (* A keyed term strips off part of the context that contains locks adding up to the codomain of the key cell, then replaces them by the domain of that cell for the body term.  Note that this includes weakening by multiple variables behind locks, as the special case when the cell is the identity (see "weaken_dim" and "weaken" below). *)
    | Key : {
        tm : ('mode, 'am, 's) term;
        cell : ('mode, 'mu, 'nu, 'cod) Modalcell.t;
        plus_tgt : ('a, 'cod, 'nu, 'mode, 'ac) plus_with_locks;
        plus_src : ('a, 'cod, 'mu, 'mode, 'am) plus_lock;
      }
        -> ('mode, 'ac, 's) term
    (* The term being bound in a 'let' is always kinetic.  Thus, if the supplied bound term is potential, the "bound term" here must be the metavariable whose value is set to that term rather than to the (potential) term itself.  We don't need a term-level "letrec" since recursion is implemented in the typechecker by creating a new global metavariable. *)
    | Let : {
        modality : ('dom, 'modality, 'mode) Modality.t;
        plus_lock : ('a, 'mode, 'modality, 'dom, 'am) plus_lock;
        tm : ('dom, 'am, kinetic) term;
        (* We include let-binding of tuple patterns. *)
        binder : ('dom, 'modality, 'mode, 'a, 'b) let_pattern;
        body : ('mode, 'b, 's) term;
      }
        -> ('mode, 'a, 's) term
    (* A 'let only' binds some variables, forming a context that doesn't extend the ambient one, and whose values are given by a term environment in the ambient context, of some dimension 'k.  The body lives in that context of only those variables, without their values.  Evaluation just evaluates the environment and then the body in it.  The context, and the type of the body, are stored only for display (the latter so that a body that doesn't synthesize on its own can be displayed with an ascription).  A let-only produced by typechecking is always kinetic, as are its bound terms and its body: a case tree in any of them is bound to a metavariable as usual.  But for display, readback can produce a potential let-only whose body is a stuck match (see Value.stuck); its bound terms are still kinetic. *)
    | Letonly : {
        termctx : ('mode, 'c, 'b) termctx;
        env : ('mode, 'a, 'k, 'b) env;
        tm : ('mode, 'b, 's) term;
        ty : ('mode, 'b, kinetic) term;
        (* Whether the display settings may abbreviate this let-only, by displaying only the names of the variables it binds, or eliding its clauses entirely if its body is a named metavariable.  This is true only for a let-only produced by readback to display a term from another context with a substitution applied to it (a metavariable or a stuck match), not for one typechecked from a let-only that the user wrote, nor for one that the "about" command was asked to display. *)
        abbreviable : bool;
      }
        -> ('mode, 'a, 's) term
    (* The stuck value of a metavariable, displayed in place of the metavariable (see Readback.readback_val): a potential term, usually a let-only around the match that the metavariable's definition is stuck on.  This is produced only by readback for display, and never evaluated.  We remember the metavariable so that unparsing can treat this as part of its definition, displaying recursive occurrences of it by name.  (Its mode is that of the head of the neutral, which might differ from that of the value if the spine projects modal fields, although in that case the value can't remember where it got stuck.) *)
    | Stuck_meta :
        ('hmode, 'x, 'b, 's) Meta.t * ('mode, 'a, potential) term
        -> ('mode, 'a, kinetic) term
    (* Abstractions and structs can appear in any kind of term.  The dimension 'n is the substitution dimension of the type being checked against (function-type or codata/record).  *)
    | Lam :
        'k variables
        * 'n D.t
        * ('dom, 'modality, 'mode, 'k, 'n) Modality.filter_dim
        * ('mode, ('a, ('modality, 'k) dim_entry) snoc, 's) Term.term
        -> ('mode, 'a, 's) term
    | Struct : ('mode, 'n, 'a, 's, 'et) struct_args -> ('mode, 'a, 's) term
    (* Matches can only appear in potential terms.  The dimension 'n is the substitution dimension of the type of the variable being matched against.  The term, and its datatype, live at a domain mode, and the window modality maps that to some other mode where the branches live. *)
    | Match : {
        window : ('dom, 'window, 'mode) Modality.t;
        plus_lock : ('a, 'mode, 'window, 'dom, 'aw) plus_lock;
        tm : ('dom, 'aw, kinetic) term;
        dim : 'n D.t;
        (* How the match was typechecked: with an explicit motive supplied by the user (a type family over the datatype's indices and the datatype itself), implicitly dependently (refining a variable in the context and the goal), or non-dependently.  This is stored only for display: the explicit motive is displayed with a "return" clause, and whether the match synthesizes when redisplayed depends on how it was checked.  Evaluation never needs it, since the branch it selects carries its own body. *)
        motive : ('mode, 'a) match_motive;
        branches : ('mode, 'a, 'n) branches Constr.Map.t;
        (* The context of a match and the type it was checked at, stored only for display.  If the match is stuck when evaluated, its evaluation environment can be read back along this context, and the match displayed as a let-only around itself (ascribed with its type, since a match doesn't synthesize). *)
        display : (('mode, 'c, 'a) termctx * ('mode, 'a, kinetic) term) option;
      }
        -> ('mode, 'a, potential) term
    (* A match of a variable belonging to a record type against a tuple pattern, "match x [ (a, b) ↦ body ]", which splits it into its fields.  Its single branch is like that of a match against a datatype with one constructor whose arguments are the fields, binding a new variable for each field, whose type is that of the corresponding component of a tuple, and permuting the context so that x can be replaced by the tuple of those variables.  But instead of reading the values of those variables off a constructor, evaluation projects the fields out of the discriminee, exactly as for a let-binding of a tuple pattern.  Thus a split never gets stuck.  Unlike a match against a higher-dimensional datatype, a split of a higher-dimensional discriminee doesn't split its boundary, which behaves like a parameter of the record type rather than an index: the new variables are ordinary variables, whose types are those of the projections of the discriminee, instantiated at the projections of its boundary.  So we store only the discriminee, and its dimension, at which evaluation projects from it.  Like a match, it can have a window modality, which annotates the discriminee and the new variables, and in whose lock the discriminee lives; since a record type has η-conversion, any modality can be a window.  Since there is only one branch, we store its data directly: the annotations of the new variables, which record for each of them the field that it is bound to, with the adjunction of its modality (see Tctx.SplitAnnote), and the name of the variable and the label of the component of the pattern for display; the cube of new variables for faces of the boundary of the discriminee that aren't split but must be rebound, if any (see split_boundary); the extension of the context by those variables, and the permutation of the extended context; and the body.  If the body failed to typecheck, it is a Failed term.  An explicit motive, if any, is stored only for display. *)
    | Split : {
        window : ('dom, 'window, 'mode) Modality.t;
        plus_lock : ('a, 'mode, 'window, 'dom, 'aw) plus_lock;
        tm : ('dom, 'aw, kinetic) term;
        dim : 'n D.t;
        boundary : ('dom, 'window, 'aw, 'a, 'a2) split_boundary;
        annotate : ('mode, 'annotations, 'mode, 'mode, 'b, 'mode) SplitAnnotate.fwd_t;
        comp : ('mode, 'b, 'mode, 'a2, unit, 'ab) Tctx.bcomp;
        perm : ('c, 'ab) permute;
        body : ('mode, 'c, potential) term;
        motive : ('mode, 'a, kinetic) term option;
      }
        -> ('mode, 'a, potential) term
    (* A potential term is "realized" by kinetic terms, or canonical types, at its leaves. *)
    | Realize : ('mode, 'a, kinetic) term -> ('mode, 'a, potential) term
    | Canonical : ('mode, 'a) canonical -> ('mode, 'a, potential) term
    (* These operations are easy to evaluate because they are dual to corresponding operations on environments.  They never appear in the output of typechecking, but they are useful when constructing terms "by hand" in OCaml code, such as in fibrancy witnesses. *)
    | Unshift :
        'n D.t * ('n, 'b, 'nb, 'mode) plusmap * ('mode, 'nb, 's) term
        -> ('mode, 'b, 's) term
    | Unact : ('m, 'n) op * ('mode, 'b, 's) term -> ('mode, 'b, 's) term
    | Shift : 'n D.t * ('n, 'b, 'nb, 'mode) plusmap * ('mode, 'b, 's) term -> ('mode, 'nb, 's) term
    (* A term that failed to typecheck, such as a component of a structure (a field of a struct, or a constructor of a datatype), allowing the rest of the term or structure to be checked and used.  Evaluating it produces a failed value (see Value.Failed), which fails silently when it is inspected. *)
    | Failed : 's energy -> ('mode, 'a, 's) term
    (* A subterm omitted from a displayed term because the term would otherwise be too large to display (see "display size").  Only readback for display produces it, so it never reaches evaluation or typechecking. *)
    | Overflow : ('mode, 'a, 's) term

  and ('k, 'n, 'dom, 'modality, 'mode, 'a) pi_args = {
    x : 'k variables;
    filter : ('dom, 'modality, 'mode, 'k, 'n) Modality.filter_dim;
    doms : ('k, 'dom, 'modality, 'mode, 'a, kinetic) modal_term_cube;
    cods : ('n, 'dom * 'modality * 'mode * 'a) CodCube.t;
  }

  and ('mode, 'n, 'a, 's, 'et) struct_args = {
    dim : 'n D.t;
    fields : ('mode * ('n * 'a * 's * 'et)) StructfieldAbwd.t;
    eta : ('s, 'et) eta;
    energy : 's energy;
  }

  (* A branch of a match binds a number of new variables.  If it is a higher-dimensional match, then each of those "variables" is actually a full cube of variables.  In addition, its context must be permuted to put those new variables before the existing variables that are now defined in terms of them.  Finally, each of the variables might be annotated by a different modality, so we include a list of such modalities and make it into a tctx extension that all have the same dimension. *)
  (* The pattern-variable display names are carried inside the "annotate" witness (one per variable, in MatchAnnote/MatchAnnotator), so unparse.ml can recover them when displaying a match branch ("about pred"). *)
  and ('mode, 'a) match_motive = [ `Explicit of ('mode, 'a, kinetic) term | `Implicit | `Nondep ]

  (* The boundary of the discriminee of a split that the split rebinds, though it doesn't split it: the free faces of the cube variable containing the discriminee that lie strictly below it (see Check.split_boundary_ctx).  These are rebound to the corresponding faces of an invisible cube of new variables, of the same dimension as that cube variable, which extends the context before the variables for the fields, and whose values on evaluation are those of the given terms of those faces, the others being missing.  Its name, that of the cube variable whose faces it replaces, is for display. *)
  and (_, _, _, _, _) split_boundary =
    | No_boundary : ('dom, 'window, 'aw, 'a, 'a) split_boundary
    | Boundary : {
        name : string option;
        tms : ('mn, ('dom, 'aw, kinetic) term option) CubeOf.t;
      }
        -> ('dom, 'window, 'aw, 'a, ('a, ('window, 'mn) dim_entry) snoc) split_boundary

  (* All the branches of a match for one constructor, of intrinsic dimension 'i: one for each partial bijection from the dimension 'n of the match to 'i. *)
  and (_, _, _) branches =
    | Branches : ('n, 'i, 'mode * 'a) BranchPbijmap.t -> ('mode, 'a, 'n) branches

  (* The type of a constructor of intrinsic dimension 'i, for a datatype of evaluation dimension 'm: one instance for each partial bijection from 'm to 'i.  Typechecking always produces a datatype of evaluation dimension zero, which has exactly one instance: the function-type written by the user, in the context degenerated by all of 'i. *)
  and (_, _, _) dataconstr =
    | Dataconstr : ('m, 'i, 'mode * 'a) ConstrtypePbijmap.t -> ('mode, 'a, 'm) dataconstr

  (* A canonical type is either a datatype or a codatatype/record. *)
  and (_, _) canonical =
    (* A datatype stores its family of constructors, whether it has recursive constructors, and also its number of indices.  (The number of indices is not determined by the constructors if there happen to be zero of them.) *)
    | Data : {
        indices : 'i Fwn.t;
        (* The dimension the datatype was evaluated at, exactly as for the [evaldim] of a codatatype: zero for one produced by typechecking, and positive only for the display-only readback of a degenerated datatype value, whose constructors then store higher-dimensional pi-types.  Evaluation ignores it, taking the dimension from its environment instead; it is stored so that the unparser can display the dimension on the "data" keyword. *)
        evaldim : 'm D.t;
        (* Each constructor is stored as its full function-type: the iterated (modal, zero-dimensional) pi-type over its argument telescope whose codomain is the datatype family applied to the parameters and indices.  It is walked on demand, evaluating and introducing the arguments (e.g. by ext_pi in match typechecking) to reach the codomain, off which the index values are read; its arity and argument names alone are available more cheaply via Telescope.pi_arity and Telescope.pi_names.  For a non-indexed datatype, where the user need not write an output type, the codomain is synthesized as the datatype applied to its parameters.  The readback of a higher-dimensionally degenerated datatype stores a higher-dimensional pi-type here; that is used only for display and is not re-evaluable. *)
        constrs : (Constr.t, ('mode, 'a, 'm) dataconstr) Abwd.t;
        recursive : Positivity.recursion;
        (* Variable-name hints, for displaying anonymous variables of this type. *)
        hints : hints;
        (* The datatype applied to its parameters, with its indices abstracted (e.g. "Vec A").  This is read back at checking time, where the current head and its argument spine (the parameters) are available in the "potential" status; then at evaluation time it lets us fill in the value-level [tyfam] directly, rather than back-patching it once the enclosing neutral is observed.  (Its type is not stored: it is recovered from the neutral this evaluates to, which carries it fully-instantiated at the current dimension.) *)
        tyfam : ('mode, 'a, kinetic) term;
      }
        -> ('mode, 'a) canonical
    | Codata : ('mode, 'm, 'n, 'mn, 'a, 'nh, 'ha, 'et) codata_args -> ('mode, 'a) canonical

  and ('mode, 'm, 'n, 'mn, 'a, 'nh, 'ha, 'et) codata_args = {
    (* An eta flag and its opacity *)
    eta : (potential, 'et) eta;
    opacity : opacity;
    (* Variable-name hints, for displaying anonymous variables of this type. *)
    hints : hints;
    (* An evaluation dimension, an intrinsic dimension (like Gel), and their sum, which is the dimension of the self variable.  Typechecking only ever produces codatatypes of evaluation dimension zero, whose self variable therefore has just the intrinsic dimension; a positive evaluation dimension arises only from the readback of a codatatype *value* that has been substituted to a higher dimension, which is display-only (see below). *)
    evaldim : 'm D.t;
    dim : 'n D.t;
    plusdim : ('m, 'n, 'mn) D.plus;
    (* A family of fields, each with a type that depends on one additional variable belonging to the codatatype itself (usually by way of its previous fields).  We retain the order of the fields by storing them in an Abwd rather than a Map so as to enable positional access as well as named access.  A higher field carries one type per instance, indexed by the evaluation dimension; see Codatafield. *)
    fields : ('mode * 'a * 'm * 'mn * 'et) CodatafieldAbwd.t;
    (* We partially compute the fibrancy fields at typechecking time, although we don't finish the computation until we need it.  Since the fibrancy fields include those of all the higher identity types, if we did all the computation eagerly it would be infinite, and if we made it Lazy in the naive way then it wouldn't be marshalable.  This is an option because the readback of a codatatype value (for display only) carries no fibrancy. *)
    fibrancy : ('mode, 'm, 'n, 'n, 'nh, 'a, 'ha, 'et) codata_fibrancy option;
    (* Fibrancy of glue-types is computed separately and stored, so we remember whether this is a glue-type. *)
    is_glue : ('mode, 'n, 'a, 'et) is_glue option;
  }

  and ('mode, 'm, 'g, 'n, 'nh, 'b, 'hb, 'et) codata_fibrancy = {
    (* We have fibrancy only when the evaluation dimension is zero. *)
    evaldim : ('m, D.zero) Eq.t;
    (* The original intrinsic gel/glue dimension *)
    glue : 'g D.t;
    (* The overall dimension.  Note that when it appears as a field of codata_args, above, these two dimensions are the same.  However, as we apply the corecursive 'id' field in computing fibrancy of higher versions of a codatatype, the overall dimension n increases but the glue dimension g does not. *)
    dim : 'n D.t;
    length : ('mode, 'b) Tctx.t;
    plusmap : (Hott.dim, 'b, 'hb, 'mode) plusmap;
    eta : (potential, 'et) eta;
    (* The codatatype itself. *)
    ty : ('mode, 'b, kinetic) term;
    dimh : (Hott.dim, 'n, 'nh) D.plus;
    (* The fields of the struct that is the output of the transport and lifting operations. *)
    trr :
      ('mode * ('n * ('hb, ('mode id, D.zero) dim_entry) snoc * potential * 'et)) StructfieldAbwd.t;
    trl :
      ('mode * ('n * ('hb, ('mode id, D.zero) dim_entry) snoc * potential * 'et)) StructfieldAbwd.t;
    (* These are one-higher-dimensional because the result of lifting lies in a degenerated version of the codatatype. *)
    liftr :
      ('mode * ('nh * ('hb, ('mode id, D.zero) dim_entry) snoc * potential * 'et)) StructfieldAbwd.t;
    liftl :
      ('mode * ('nh * ('hb, ('mode id, D.zero) dim_entry) snoc * potential * 'et)) StructfieldAbwd.t;
  }

  (* A version of an environment that involves terms rather than values.  Used mainly when reading back metavariables.  The first argument is the mode, the second is the checked-length of the context *in* which the environment is defined (its domain, as a context morphism), the third is its dimension, and the fourth is the checked-length of the context of types of the values in the environment (its codomain, as a context morphism).  *)
  and (_, _, _, _) env =
    | Emp : 'mode Mode.t * 'n D.t -> ('mode, 'a, 'n, 'mode emp) env
    | Ext : {
        env : ('mode, 'a, 'n, 'b) env;
        filter : ('dom, 'modality, 'mode, 'm, 'n) Modality.filter_dim;
        plus : ('m, 'k, 'mk) D.plus;
        values : ('mk, 'dom, 'modality, 'mode, 'a, kinetic) modal_term_cube;
      }
        -> ('mode, 'a, 'n, ('b, ('modality, 'k) dim_entry) snoc) env
    (* A Lock lifts a term environment to a context extended by a lock for one generating modality, paralleling Value.Lock and Ctx.Ordered.Lock; a more general key is represented by a Prekey on top of Locks.  There is a decision to be made here about how to deal with locks in a term environment.  The problem is that the part of the environment to the left of a lock must be defined in a context that has that lock removed, along with everything to its right.  But simply removing variables from the context fubars the De Bruijn indices.  We could replace the removed indices in the context by a placeholder that extends out its length while containing no data.  Instead, we choose to allow the domain length of a term environment to increase when we pass a lock.  This means when working with such environments we must shrink the domain context when we pass a lock. *)
    | Lock : {
        env : ('cod, 'a, 'n, 'b) env;
        gen : ('mode, 'g, 'cod) Modality.gen;
        plus_tgt : ('a, 'cod, ('cod Modality.id, 'g) snoc, 'mode, 'ac) plus_with_locks;
      }
        -> ('mode, 'ac, 'n, ('b, 'g lock_entry) snoc) env
    (* A prekey acts by a key cell on all the values of a term environment (the term-level analogue of Value.Prekey).  It doesn't change the mode or the codomain context, but unlike its value-level analogue it does mediate the domain context: the environment inside is valid in a context locked by the cell's vertical source, while the whole is valid in a context locked by its vertical target (over a common base), as when a parametric locker's counit has discharged the locks that a metavariable was created behind. *)
    | Prekey : {
        env : ('mode, 'asrc, 'n, 'b) env;
        cell : ('mode, 'pmu, 'pnu, 'pcod) Modalcell.t;
        plus_src : ('a, 'pcod, 'pmu, 'mode, 'asrc) plus_lock;
        plus_tgt : ('a, 'pcod, 'pnu, 'mode, 'atgt) plus_with_locks;
      }
        -> ('mode, 'atgt, 'n, 'b) env

  (* A termctx is a data structure analogous to a Ctx.t, but using terms rather than values (and thus we will not explain its structure here; see ctx.ml).  This is used to store the context of a metavariable, as the value context containing level variables is too volatile to store there.  We also store it (lazily) with a codatatype that has higher fields, so we can use it to read back the closure environment to degenerate it. *)

  (* A binding in a termctx is usually known, with a type and possibly a value (if it is let-bound).  It can also be missing: a face of a cube of variables that doesn't exist (see Value.Binding), with the error to report if it is accessed. *)
  and ('mode, 'b) binding =
    | Known of { ty : ('mode, 'b, kinetic) term; tm : ('mode, 'b, kinetic) term option }
    | Missing of Reporter.Code.t

  and (_, _) has_fields =
    | No_fields : ('m, N.zero) has_fields
    | Has_fields : (D.zero, 'f2) has_fields

  (* An entry extends the checked context 'b to 'bb, as specified by its vars: either a cube of variables or, for an alias, nothing (see Tctx.vars).  The bindings live in 'bb (before locking).  Independently, the entry is either visible or invisible to the raw world. *)
  and ('dom, 'modality, 'mode, 'f, 'n, 'b, 'bb, 'bm) entry = {
    (* The reason for the dimension "snoc" here is so that some of the terms and types in these bindings can refer to other ones.  Of course it should really be only the *later* ones that can refer to the *earlier* ones, but we don't have a way to specify that in the type parameters. *)
    plus_lock : ('bb, 'mode, 'modality, 'dom, 'bm) plus_lock;
    bindings : ('n, ('dom, 'bm) binding) CubeOf.t;
    vis : ('dom, 'modality, 'mode, 'bb, 'bm, 'f, 'n) visibility;
    vars : ('modality, 'n, 'b, 'bb) vars;
  }

  and (_, _, _, _, _, _, _) visibility =
    | Vis :
        ( 'dom,
          'modality,
          'mode,
          'b,
          'bm,
          'm,
          'n,
          'mn,
          'f1,
          'f2,
          'f,
          ('dom, 'bm, kinetic) term )
        vis_data
        -> ('dom, 'modality, 'mode, 'b, 'bm, 'f, 'mn) visibility
    | Invis : {
        hints : hints;
        name : string option;
      }
        -> ('dom, 'modality, 'mode, 'b, 'bm, N.zero, 'n) visibility

  (* Vis means the cube of internal variables are visible to the parser as a list of cubes of variables, the list-of-cubes being obtained by decomposing the dimension as a sum.  Note that the division into a cube and non-cube part, and the sum of dimensions, are only relevant for looking up *raw* indices: they are invisible to the checked world, whose indices store the total face of mn.  If vis is omitted,  *)
  and ('dom, 'modality, 'mode, 'b, 'bm, 'm, 'n, 'mn, 'f1, 'f2, 'f, 'fldty) vis_data = {
    dim : 'm D.t;
    plusdim : ('m, 'n, 'mn) D.plus;
    (* We use an indexed cube to automatically count how many raw variables appear, by starting with zero and incrementing it for each entry in the cube.  It's tempting to want to start instead from the previous raw length of the context, thereby eliminating the "plus" parameter of Snoc, below; but this causes problems with telescopes (forwards contexts), used in Bindsome, whose raw indices are forwards natural numbers instead. *)
    names : (N.zero, 'n, binder_name, 'f1) NICubeOf.t;
    (* While typechecking a record, we expose the "self" variable as a list of "illusory" variables, visible only to raw terms, that are substituted at typechecking time with the fields of self.  The type has_fields enforces that if 'f2 is nonzero, so that we're checking a record in this way, then 'm must be zero.  In the record case, the dimension 'n is the "gel dimension" of the record type being checked, so that 'names' above names all the boundary variables and then ends with the unnamed self variable that is "split" into all the field variables. *)
    hasfields : ('m, 'f2) has_fields;
    (* We also allow a vector of "field view" variables that look to the user like ordinary variables but actually expand *at typechecking time* to field projections of the top invisible variable.  Each of them also stores its type as a term, but we allow an arbitrary object to also be stored here so we can use the same record type for value contexts. *)
    fields : (D.zero Field.t * string * 'fldty, 'f2) Bwv.t;
    fplus : ('f1, 'f2, 'f) N.plus;
  }

  and (_, _, _) ordered_termctx =
    | Emp : 'mode Mode.t -> ('mode, N.zero, (unit id, 'mode proj) suc) ordered_termctx
    (* I really want to call this "Snoc", but OCaml's typechecker is not properly bidirectional, so it ends up confusing such a constructor with the like-named constructor of Bwd.  *)
    | Ext :
        ('mode, 'a, 'b) ordered_termctx
        * ('dom, 'modality, 'mode, 'x, 'n, 'b, 'bb, 'bm) entry
        * ('a, 'x, 'ax) N.plus
        -> ('mode, 'ax, 'bb) ordered_termctx
    | Lock :
        ('cod, 'a, 'b) ordered_termctx * ('dom, 'modality, 'cod) Modality.gen
        -> ('dom, 'a, ('b, 'modality lock_entry) snoc) ordered_termctx
    (* A weakening entry increases the raw length by one but stores no checked variables, only a Code.t to raise on lookup of the dataless variable.  Mirrors Ctx.Ordered.Weaken. *)
    | Weaken :
        ('mode, 'a, 'b) ordered_termctx * Reporter.Code.t
        -> ('mode, 'a N.suc, 'b) ordered_termctx

  and ('mode, 'a, 'b) termctx =
    | Permute : ('a, 'i) N.permute * ('mode, 'i, 'b) ordered_termctx -> ('mode, 'a, 'b) termctx
end

include Term

(* The type of a higher codata field of a codatatype of evaluation dimension zero, which is what typechecking produces: there is exactly one instance, namely the declaration form "x .fld.e… : A", whose type lives in the context degenerated by the whole intrinsic dimension of the field.  (A codatatype of positive evaluation dimension, which arises only from readback for display, has one instance per partial bijection instead.) *)
let declared_fieldtype : type i gmode b.
    (D.zero, i, gmode * b) FieldtypePbijmap.t -> (D.zero, i, gmode * b) FieldtypeFam.t =
 fun tys ->
  FieldtypePbijmap.find (Pbij (ins_zero D.zero, shuffle_zero (FieldtypePbijmap.intrinsic tys))) tys

(* Conversely, assemble that unique instance into a pbijmap, when checking a higher field declaration. *)
let singleton_fieldtype : type i gmode b rb.
    i D.t ->
    (i, b, rb, gmode) plusmap ->
    (gmode, rb, kinetic) term ->
    (D.zero, i, gmode * b) FieldtypePbijmap.t =
 fun i plusmap ty ->
  FieldtypePbijmap.build D.zero i
    {
      build =
        (fun (type s r) (pbij : (D.zero, s, i, r) pbij) : (s, r, gmode * b) FieldtypeFam.t ->
          let Eq = eq_of_zero_pbij pbij in
          Fieldtype (plusmap, ty));
    }

(* Similarly, the type of a constructor of a datatype of evaluation dimension zero has exactly one instance, the one that the user declared. *)
let declared_constrtype : type i mode b.
    (D.zero, i, mode * b) ConstrtypePbijmap.t -> (D.zero, i, mode * b) ConstrtypeFam.t =
 fun tys ->
  ConstrtypePbijmap.find
    (Pbij (ins_zero D.zero, shuffle_zero (ConstrtypePbijmap.intrinsic tys)))
    tys

let singleton_dataconstr : type i mode b rb.
    i D.t -> (i, b, rb, mode) raising -> (mode, rb, kinetic) term -> (mode, b, D.zero) dataconstr =
 fun i raising ty ->
  Dataconstr
    (ConstrtypePbijmap.build D.zero i
       {
         build =
           (fun (type s r) (pbij : (D.zero, s, i, r) pbij) : (s, r, mode * b) ConstrtypeFam.t ->
             let Eq = eq_of_zero_pbij pbij in
             Constrtype (raising, ty));
       })

(* Record a branch in a match being built, for a given constructor and partial bijection. *)
let add_branch : type mode a n s i r.
    Constr.t ->
    (n, s, i, r) pbij ->
    (s, r, mode * a) BranchFam.t ->
    (mode, a, n) branches Constr.Map.t ->
    (mode, a, n) branches Constr.Map.t =
 fun constr pbij br branches ->
  let i = cod_pbij pbij in
  let brs : (n, i, mode * a) BranchPbijmap.t =
    match Constr.Map.find_opt constr branches with
    | None -> BranchPbijmap.build (dom_pbij pbij) i { build = (fun _ -> Unchecked_branch) }
    | Some (Branches brs) -> (
        match D.compare i (BranchPbijmap.intrinsic brs) with
        | Eq -> brs
        | Neq -> Reporter.fatal (Anomaly "branches for constructors of different dimensions")) in
  Constr.Map.add constr (Branches (BranchPbijmap.set pbij br brs)) branches

(* Find the name of the (n+1)st abstracted variable, where n is the length of a supplied argument list.  Doesn't "look through" branches or cobranches or into leaves. *)
let rec nth_var : type mode a b s. (mode, a, s) term -> b Bwd.t -> any_variables option =
 fun tr args ->
  match tr with
  | Lam (x, _, _, body) -> (
      match args with
      | Emp -> Some (Any x)
      | Snoc (args, _) -> nth_var body args)
  | _ -> None

let pi : type mode modality a.
    D.zero variables ->
    (mode, modality, a, kinetic) modal_term ->
    (mode, (a, (modality, D.zero) dim_entry) snoc, kinetic) term ->
    (mode, a, kinetic) term =
 fun x (Modal (modality, plus, dom)) cod ->
  let filter = Modality.filter_zero modality in
  Pi
    {
      x;
      filter;
      doms = Modal (modality, plus, CubeOf.singleton dom);
      cods = CodCube.singleton (Cod (filter, cod));
    }

let app fn modality al arg =
  App
    (Kinetic, fn, D.zero, Modality.filter_zero modality, Modal (modality, al, CubeOf.singleton arg))

let appid fn mode arg =
  App
    ( Kinetic,
      fn,
      D.zero,
      Modality.filter_id mode D.zero,
      Modal (Modality.id mode, plus_no_lock mode, CubeOf.singleton arg) )

let apps fn mode args =
  List.fold_left (fun f -> app f (Modality.id mode) (plus_no_lock mode)) fn args

(* let constr name args = Constr (name, D.zero, List.map CubeOf.singleton args) *)

(* A non-modal field projection, whose lock is the identity. *)
let modal_id : type mode a s.
    mode Mode.t -> (mode, a, s) term -> (mode, mode Modality.id, a, s) modal_term =
 fun mode tm -> Modal (Modality.id mode, plus_no_lock mode, tm)

let field mode tm f ins = Field (Kinetic, modal_id mode tm, f, ins)

(* Weakening as a special case of keys *)
let weaken_gen : type mode mu cod a am ac s.
    (a, cod, mu, mode, am) plus_lock ->
    (mode, am, s) term ->
    (a, cod, mu, mode, ac) plus_with_locks ->
    (mode, ac, s) term =
 fun plus_src tm plus_tgt ->
  (* We short-circuit null weakenings. *)
  match (plus_src, plus_tgt) with
  | Plus_lock (Zero _, Zero), Plus_with_locks (Zero, Zero _) -> tm
  | _ -> Key { plus_src; tm; plus_tgt; cell = Modalcell.id (plus_lock_modality plus_src) }

(* Weakening by one variable, of a given dimension and modality, with no lock in between. *)
let weaken_dim : type mode b dom annote n s.
    n D.t ->
    (dom, annote, mode) Modality.t ->
    (mode, b, s) term ->
    (mode, (b, (annote, n) dim_entry) snoc, s) term =
 fun n modality tm ->
  let mode = Modality.tgt modality in
  weaken_gen (plus_no_lock mode) tm (plus_with_locks_dim (plus_with_no_locks mode) n modality)

(* Most often, the variable is zero-dimensional with the identity modality. *)
let weaken : type mode b s.
    mode Mode.t ->
    (mode, b, s) term ->
    (mode, (b, (mode Modality.id, D.zero) dim_entry) snoc, s) term =
 fun mode tm -> weaken_dim D.zero (Modality.id mode) tm

(* Lock a term environment by a modality, given the extensions of its domain and codomain by locks for that modality.  Each generator of the modality yields a Lock, whose domain extension consists of the corresponding lock in the given domain extension together with the dimension entries after it.  Any dimension entries before the innermost lock are accounted for by an identity Prekey. *)
let rec lock_term_env : type dom mu cod a amu m b bmu.
    (cod, a, m, b) env ->
    (a, cod, mu, dom, amu) plus_with_locks ->
    (b, cod, mu, dom, bmu) plus_lock ->
    (dom, amu, m, bmu) env =
 fun env plus_tgt plus ->
  match plus with
  | Plus_lock (Zero (Eq mode), Zero) -> (
      match plus_tgt with
      | Plus_with_locks (Zero, Zero _) -> env
      | _ ->
          Prekey
            { env; cell = Modalcell.id (Modality.id mode); plus_src = plus_no_lock mode; plus_tgt })
  | Plus_lock (Suc (lock, Inject (Lock_lock g), Suc (Zero, Lock _)), Suc (comp, Lock g')) ->
      let Eq = Modality.Gen.src_uniq g g' in
      let Eq = Modality.Gen.tgt_uniq g g' in
      let (Split_lock (rest, g'', last)) = split_lock plus_tgt in
      let Eq = Modality.Gen.src_uniq g g'' in
      let Eq = Modality.Gen.tgt_uniq g g'' in
      Lock { env = lock_term_env env rest (Plus_lock (lock, comp)); gen = g; plus_tgt = last }

(* Whether a term failed to typecheck.  We look through wrappers that act on a single subterm, such as weakenings and degeneracies, since such a wrapper of a failed term also evaluates to a failed value. *)
let rec is_failed : type mode a s. (mode, a, s) term -> bool = function
  | Failed _ -> true
  | Act (_, tm, _, _) -> is_failed tm
  | Key { tm; _ } -> is_failed tm
  | Realize tm -> is_failed tm
  | Unshift (_, _, tm) -> is_failed tm
  | Unact (_, tm) -> is_failed tm
  | Shift (_, _, tm) -> is_failed tm
  | _ -> false

(* A telescope is a list of types, each dependent on the previous ones.  Note that 'a and 'ab are lists of dimensions, but 'b is just a forwards natural number counting the number of *zero-dimensional* variables added to 'a to get 'ab.  The variables bound in a telescope are all zero-dimensional, but they can be nontrivially modally annotated.  *)
module Telescope = struct
  type ('mode, 'a, 'b, 'ab) t =
    | Emp : ('mode, 'a, Fwn.zero, 'a) t
    | Ext :
        string option
        * ('mode, 'modality, 'a, kinetic) modal_term
        * ('mode, ('a, ('modality, D.zero) dim_entry) snoc, 'b, 'ab) t
        -> ('mode, 'a, 'b Fwn.suc, 'ab) t

  let rec pis : type mode a b ab.
      (mode, a, b, ab) t -> (mode, ab, kinetic) term -> (mode, a, kinetic) term =
   fun doms cod ->
    match doms with
    | Emp -> cod
    | Ext (x, dom, doms) ->
        pi (singleton_variables D.zero (binder_name_of_option x)) dom (pis doms cod)

  (* Whether any of the types in a telescope failed to typecheck (see Check.check_tel). *)
  let rec has_failed : type mode a b ab. (mode, a, b, ab) t -> bool = function
    | Emp -> false
    | Ext (_, Modal (_, _, ty), doms) -> is_failed ty || has_failed doms
end

(* Count the number of zero-dimensional pi-types on the front of a term, i.e. the length of the argument telescope of the constructor whose function-type this is, without reconstructing the telescope.  Used to determine a datatype constructor's arity from its stored function-type.  We peel only zero-dimensional pis: a dimension-killing modality can have a zero-dimensional domain cube on a positive-dimensional pi, which must not be counted, and the codomain of a higher pi is not a constructor argument. *)
let rec pi_arity : type mode a. (mode, a, kinetic) term -> Fwn.wrapped = function
  | Pi { x = _; filter; doms = Modal (modality, _, _); cods } -> (
      match D.compare_zero (CodCube.dim cods) with
      | Pos _ -> Wrap Zero
      | Zero ->
          let Eq = Modality.filter_uniq filter (Modality.filter_zero modality) in
          let (Cod (cfilter, cod)) = CodCube.find_top cods in
          let Eq = Modality.filter_uniq cfilter (Modality.filter_zero modality) in
          let (Wrap n) = pi_arity cod in
          Wrap (Suc n))
  (* A constructor that failed to typecheck has no known arity, so anything that needs it fails dependently. *)
  | tm when is_failed tm -> Reporter.fatal (Dependent "arity of failed constructor")
  | _ -> Wrap Zero

(* Collect the binder names of the zero-dimensional pi-types on the front of a term, in order, as a plain list — the names of the argument telescope of the constructor whose function-type this is, without reconstructing the telescope.  Used to name the pattern variables when displaying a "split". *)
let rec pi_names : type mode a. (mode, a, kinetic) term -> string option list = function
  | Pi { x; filter; doms = Modal (modality, _, _); cods } -> (
      match D.compare_zero (CodCube.dim cods) with
      | Pos _ -> []
      | Zero ->
          let Eq = Modality.filter_uniq filter (Modality.filter_zero modality) in
          let (Cod (cfilter, cod)) = CodCube.find_top cods in
          let Eq = Modality.filter_uniq cfilter (Modality.filter_zero modality) in
          option_of_binder_name (top_variable x) :: pi_names cod)
  | _ -> []

let rec dim_term_env : type mode a n b. (mode, a, n, b) env -> n D.t = function
  | Emp (_, n) -> n
  | Ext { env; _ } -> dim_term_env env
  | Lock { env; _ } -> dim_term_env env
  | Prekey { env; _ } -> dim_term_env env

let dim_entry : type dom modality mode bb f n bm b.
    (dom, modality, mode, f, n, b, bb, bm) entry -> n D.t = function
  | { bindings; _ } -> CubeOf.dim bindings

let plus_lock_entry : type dom modality mode bb f n bm b.
    (dom, modality, mode, f, n, b, bb, bm) entry -> (bb, mode, modality, dom, bm) plus_lock =
  function
  | { plus_lock; _ } -> plus_lock

let modality_entry : type dom modality mode bb f n bm b.
    (dom, modality, mode, f, n, b, bb, bm) entry -> (dom, modality, mode) Modality.t =
 fun e -> plus_lock_modality (plus_lock_entry e)

module Termctx = struct
  type ('mode, 'a, 'b) ordered = ('mode, 'a, 'b) ordered_termctx
  type ('mode, 'a, 'b) t = ('mode, 'a, 'b) termctx

  let rec ordered_tctx : type mode a b. (mode, a, b) ordered_termctx -> (mode, b) Tctx.t = function
    | Emp mode -> Path (Suc (Zero, Proj mode), Unit)
    | Ext (ctx, e, _) -> ext_vars (ordered_tctx ctx) e.vars (dim_entry e) (modality_entry e)
    | Lock (ctx, modality) -> Tctx.suc (ordered_tctx ctx) (Lock modality)
    | Weaken (ctx, _) -> ordered_tctx ctx

  let tctx (Permute (_, ctx)) = ordered_tctx ctx

  (* The number of checked entries (cubes of variables) in a term context, i.e. the length of its checked context ignoring locks.  Aliases and weakenings don't extend the checked context, so they don't count. *)
  let rec ordered_length : type mode a b. (mode, a, b) ordered_termctx -> int = function
    | Emp _ -> 0
    | Lock (ctx, _) -> ordered_length ctx
    | Weaken (ctx, _) -> ordered_length ctx
    | Ext (ctx, { vars = Vars; _ }, _) -> ordered_length ctx + 1
    | Ext (ctx, { vars = Alias; _ }, _) -> ordered_length ctx

  let ordered_ext_let : type dom modality mode a b bm.
      (mode, a, b) ordered_termctx ->
      binder_name ->
      ((b, (modality, D.zero) dim_entry) snoc, mode, modality, dom, bm) plus_lock ->
      (dom, bm) binding ->
      (mode, a N.suc, (b, (modality, D.zero) dim_entry) snoc) ordered_termctx =
   fun ctx x plus_lock b ->
    Ext
      ( ctx,
        {
          plus_lock;
          bindings = CubeOf.singleton b;
          vis =
            Vis
              {
                dim = D.zero;
                plusdim = D.plus_zero D.zero;
                names = NICubeOf.singleton x;
                hasfields = No_fields;
                fields = Emp;
                fplus = Zero;
              };
          vars = Vars;
        },
        Suc Zero )

  let ext_let (Permute (p, ctx)) al xs b =
    let ctx = ordered_ext_let ctx al xs b in
    Permute (Insert (p, Top), ctx)

  let ext (Permute (p, ctx)) al xs ty =
    let ctx = ordered_ext_let ctx al xs (Known { ty; tm = None }) in
    Permute (Insert (p, Top), ctx)

  let rec ordered_mode : type mode a b. (mode, a, b) ordered_termctx -> mode Mode.t = function
    | Emp mode -> mode
    | Ext (ctx, _, _) -> ordered_mode ctx
    | Lock (_, lock) -> Modality.Gen.src lock
    | Weaken (ctx, _) -> ordered_mode ctx

  let mode (Permute (_, ctx)) = ordered_mode ctx

  (* Remove *all* locks at the end of a context. *)

  type (_, _, _) ordered_remove_locks =
    | Ordered_remove_locks :
        ('cod, 'a, 'b) ordered * ('b, 'cod, 'modality, 'mode, 'bc) plus_lock * 'b ends_without_lock
        -> ('mode, 'a, 'bc) ordered_remove_locks

  let rec ordered_remove_locks : type mode a bc.
      (mode, a, bc) ordered -> (mode, a, bc) ordered_remove_locks =
   fun ctx ->
    match ctx with
    | Emp _ -> Ordered_remove_locks (ctx, plus_no_lock (ordered_mode ctx), Without_lock_proj)
    | Ext (_, { vars = Vars; _ }, _) ->
        Ordered_remove_locks (ctx, plus_no_lock (ordered_mode ctx), Without_lock_dim)
    (* We can only remove locks below an alias if there aren't any, since the alias's bindings live in its context. *)
    | Ext (ctx', ({ vars = Alias; _ } as e), af) -> (
        match ordered_remove_locks ctx' with
        | Ordered_remove_locks (ctx', (Plus_lock (Zero _, Zero) as plus), wl) ->
            Ordered_remove_locks (Ext (ctx', e, af), plus, wl)
        | _ -> Reporter.fatal (Anomaly "removing locks below an alias"))
    | Weaken (ctx, code) ->
        let (Ordered_remove_locks (ctx, plus, wl)) = ordered_remove_locks ctx in
        Ordered_remove_locks (Weaken (ctx, code), plus, wl)
    | Lock (ctx, g) ->
        let (Ordered_remove_locks (ctx, plus, wl)) = ordered_remove_locks ctx in
        Ordered_remove_locks (ctx, plus_lock_suc plus g, wl)

  type (_, _) remove_locks =
    | Remove_locks :
        ('cod, 'a, 'b) t * ('b, 'cod, 'modality, 'mode, 'bc) plus_lock
        -> ('mode, 'bc) remove_locks

  let remove_locks : type mode a bc. (mode, a, bc) t -> (mode, bc) remove_locks =
   fun (Permute (p, ctx)) ->
    let (Ordered_remove_locks (ctx, plus, _)) = ordered_remove_locks ctx in
    Remove_locks (Permute (p, ctx), plus)
end

(* Merge the binder names stored in a termctx, which carry display hints for anonymous variables, into a flat scope of raw variable names such as is stored for a hole.  Raw names that are present take precedence; absent ones pick up the hints (if any) from the corresponding termctx binder.  This is used when generating display names for the context of a hole. *)
let rec ordered_hole_vars : type mode a b.
    (mode, a, b) ordered_termctx -> (string option, a) Bwv.t -> (binder_name, a) Bwv.t =
 fun ctx vars ->
  match ctx with
  | Emp _ ->
      let Emp = vars in
      Emp
  | Lock (ctx, _) -> ordered_hole_vars ctx vars
  | Weaken (ctx, _) ->
      (* The dataless weakening variable has no display name of its own; strip it and give it an anonymous hint. *)
      let (Snoc (vars, x)) = vars in
      Snoc (ordered_hole_vars ctx vars, binder_name_of_option x)
  | Ext (ctx, entry, af) -> (
      let vars, xs = Bwv.unappend af vars in
      let rest = ordered_hole_vars ctx vars in
      match entry.vis with
      | Invis _ ->
          let Zero = af in
          rest
      | Vis { names = cube; fplus; _ } ->
          let xs, fs = Bwv.unappend fplus xs in
          (* First merge the raw names into the cube of binder names, consuming the Bwv from the right so that its indices match the cube's. *)
          let module TR = NICubeOf.Traverse (struct
            type 'a t = (string option, 'a) Bwv.t
          end) in
          let merge : type left m n.
              (m, n) sface ->
              (left, m, binder_name) NFamOf.t ->
              (string option, left N.suc) Bwv.t ->
              (string option, left) Bwv.t * (left, m, binder_name) NFamOf.t =
           fun _ (NFamOf y) (Snoc (xs, x)) ->
            match x with
            | Some x -> (xs, NFamOf (`Named x))
            | None -> (
                match y with
                | `Anon _ -> (xs, NFamOf y)
                | `Named _ -> (xs, NFamOf (`Anon no_hints))) in
          let _, merged = TR.fold_map_right { foldmap = (fun fb y xs -> merge fb y xs) } cube xs in
          (* Then convert the merged cube of binder names back into a Bwv. *)
          let module TL = NICubeOf.Traverse (struct
            type 'a t = (binder_name, 'a) Bwv.t
          end) in
          let _, xs =
            TL.fold_map_left
              { foldmap = (fun _ acc (NFamOf y) -> (NFamOf y, Snoc (acc, y))) }
              Emp merged in
          (* Field variables have no hints. *)
          let fs = Bwv.map binder_name_of_option fs in
          Bwv.bappend af rest (Bwv.bappend fplus xs fs))

let hole_vars : type mode a b.
    (mode, a, b) termctx -> (string option, a) Bwv.t -> (binder_name, a) Bwv.t =
 fun (Permute (p, ctx)) vars ->
  Bwv.permute (ordered_hole_vars ctx (Bwv.permute vars p)) (N.perm_inv p)
