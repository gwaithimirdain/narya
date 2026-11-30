open Util
open Tbwd
open Dim
open Modal
open Tctx
open Term
open Value

(* When checking a case tree (a "potential" term), we have to retain some information about the definition being checked.  Specifically, we remember:
   1. The name of the top-level constant (or metavariable) being defined.
   2. The arguments that it has been applied to so far at this point in the case tree.  These all start out as variables (coming from abstraction nodes in the case tree); but after checking matches, some of them get substituted by constructor expressions.
   3. A "hypothesizing" callback that allows us to say "if I were to return such-and-such a term from my current typechecking problem, what would the resulting definition of the top-level constant (or metavariable) be?"  This is used when typechecking comatches and codata (and, potentially one day, matches and data as well, such as for HITs) whose later branches depend on the *values* of previous ones.  So as we typecheck the branches of such a thing, we collect a partial definition including all the branches that have been typechecked so far, and temporarily bind the constant to that value while typechecking later branches.  And in order that this is correct, whenever we pass *inside* a case tree construct (lambda, match, or comatch) we wrap the outer callback in an inner one that inserts the correct construct to the hypothesized term.  (It's tempting to think of implementing this with algebraic effects rather than an explicit callback, but I found the purely functional version easier to get correct, even if it does involve passing around more arguments.)

   We parametrize this "status" datatype over the energy of the term (kinetic or potential), since only potential terms have any status to remember.  This implies that status also serves the purpose of recording which kind of term we are checking, so we don't need to pass that around separately. *)
type (_, _) potential_head =
  (* For typechecking higher coinductive types and higher coinduction, we allow a nonzero dimension.  We also store the mode, so that it remains available when the head is buried inside a mode-crossing application spine. *)
  | Constant : Constant.t * 'mode Mode.t * 'n D.t -> ('mode, 'mode emp) potential_head
  | Meta : ('mode, 'x, 'a, potential) Meta.t * ('mode, 'n, 'a) env -> ('mode, 'a) potential_head

let head_of_potential : type mode a. (mode, a) potential_head -> (mode, kinetic) Value.head =
  function
  | Constant (name, _, n) -> Const { name; ins = ins_zero n }
  | Meta (meta, env) -> Meta { meta; kind = Global_meta; env; ins = ins_zero (dim_env env) }

let mode_of_potential : type mode a. (mode, a) potential_head -> mode Mode.t = function
  | Constant (_, mode, _) -> mode
  | Meta (meta, _) -> Meta.mode meta

type (_, _, _) status =
  | Kinetic : ('mode, 'b, kinetic) status
  (* The head (the constant or metavariable being defined) lives at its own mode, which differs from the current checking mode when the spine of arguments crosses a modal field projection (i.e. when we are checking the component of a modal field in a comatch or tuple).  The hypothesizing callback takes a term in the current context to a definition of the head in its own context. *)
  | Potential :
      ('hmode, 'a) potential_head
      * ('hmode, 'mode, 'any, live, kinetic) apps
      * (('mode, 'b, potential) term -> ('hmode, 'a, potential) term)
      -> ('mode, 'b, potential) status

let energy : type mode b s. (mode, b, s) status -> s energy = function
  | Kinetic -> Kinetic
  | Potential _ -> Potential

let realize : type mode b s. (mode, b, s) status -> (mode, b, kinetic) term -> (mode, b, s) term =
 fun status tm ->
  match status with
  | Potential _ -> Realize tm
  | Kinetic -> tm

let pop_status : type mode b dom n modality s.
    n D.t ->
    (dom, modality, mode, n, n) Modality.filter_dim ->
    (mode, (b, (modality, n) dim_entry) snoc, s) status ->
    (mode, b, s) status =
 fun n f -> function
  | Kinetic -> Kinetic
  | Potential (head, apps, hyp) -> Potential (head, apps, fun x -> hyp (weaken_dim n f x))
