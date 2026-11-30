open Util
open Term
open Value
open Reporter
open Origin

let phead : type mode s. (mode, s) head -> printable = function
  | Const { name; _ } -> PConstant name
  | Meta { meta; _ } -> PMeta meta
  | Var _ -> PString "(variable)"
  | UU _ -> PString "(UU)"
  | Pi _ -> PString "(pi)"
  | Stuck _ -> PString "(stuck)"

type printable +=
  | PLevel : level -> printable
  | PTerm : ('mode, 'a, 'b) Ctx.t * ('mode, 'b, 's) term -> printable
  | (* A head, read back only if it is printed.  Reading back a head can be expensive, e.g. for a metavariable with a nontrivial environment, and an equality check records the heads it finds unequal in case it has to report them, but usually doesn't.  The head is stored with its spine, since a variable whose fields are visible as field variables is displayed together with the leading projection of its spine (see Readback.readback_unequal_head). *)
      PHead :
      ('mode, 'a, 'b) Ctx.t * ('mode, kinetic) head * ('mode, 'mode, 'any, live, kinetic) apps
      -> printable
  | PVal : ('mode, 'a, 'b) Ctx.t * ('mode, kinetic) value -> printable
  | PNormal : ('mode, 'a, 'b) Ctx.t * 'mode normal -> printable
  | (* When printing a hole we use a termctx, since that's what we store anyway, and we would also have to read back a value context anyway in order to unparse it. *)
      PHole :
      Origin.t * (string option, 'a) Bwv.t * ('mode, 'a, 'b) termctx * ('mode, 'b, kinetic) term
      -> printable
