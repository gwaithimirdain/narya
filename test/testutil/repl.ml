open Util
open Dim
open Core
open Tctx
open Origin
open Readback
open Reporter
open Parser
open Unparse
open Print
open Norm
open Check
open Term
open Value
open Raw
open Asai.Range
open Testmode

let parse_term (tm : string) : N.zero check located =
  let p = Parse.Term.parse (`String { content = tm; title = Some "user-supplied term" }) in
  let (Wrap tm) = Parse.Term.final p in
  Postprocess.process Emp tm

let check_type (rty : N.zero check located) : (_, test_mode emp, kinetic) term =
  Reporter.trace "when checking type" @@ fun () ->
  check Kinetic (Ctx.empty test_mode) rty (universe test_mode D.zero)

let check_term (rtm : N.zero check located) (ety : (_, kinetic) value) :
    (_, test_mode emp, kinetic) term =
  Reporter.trace "when checking term" @@ fun () -> check Kinetic (Ctx.empty test_mode) rtm ety

let assume (name : string) (ty : string) : unit =
  Global.run @@ fun () ->
  let p = Parse.Term.parse (`String { title = Some "constant name"; content = name }) in
  match Parse.Term.final p with
  | Wrap { value = Ident (name, _); _ } ->
      Scope.check_name name None;
      let const = Scope.define name in
      let rty = parse_term ty in
      let cty = check_type rty in
      Global.add const
        (Definition
           { mode = test_mode; tm = `Axiom; ty = cty; recursion = Some Recursion.empty_summary })
  | _ -> fatal (Invalid_constant_name ([ name ], None))

let def (name : string) (ty : string) (tm : string) : unit =
  Global.run @@ fun () ->
  let p = Parse.Term.parse (`String { title = Some "constant name"; content = name }) in
  match Parse.Term.final p with
  | Wrap { value = Ident (name, _); _ } ->
      Reporter.tracef "when defining %s" (String.concat "." name) @@ fun () ->
      Scope.check_name name None;
      let const = Scope.define name in
      let rty = parse_term ty in
      let rtm = parse_term tm in
      let cty = check_type rty in
      let ety = eval_term (Emp (test_mode, D.zero)) cty in
      Reporter.trace "when checking case tree" @@ fun () ->
      Global.add const (Definition { mode = test_mode; tm = `Axiom; ty = cty; recursion = None });
      let tree, recursion =
        Recursion.entity (Const const) @@ fun () ->
        check
          (Potential (Constant (const, test_mode, D.zero), Emp, fun x -> x))
          (Ctx.empty test_mode) rtm ety in
      Global.add const
        (Definition { mode = test_mode; tm = `Defined tree; ty = cty; recursion = Some recursion })
  | _ -> fatal (Invalid_constant_name ([ name ], None))

let equal_at (tm1 : string) (tm2 : string) (ty : string) : unit =
  Global.run @@ fun () ->
  let rty = parse_term ty in
  let rtm1 = parse_term tm1 in
  let rtm2 = parse_term tm2 in
  let cty = check_type rty in
  let ety = eval_term (Emp (test_mode, D.zero)) cty in
  let ctm1 = check_term rtm1 ety in
  let ctm2 = check_term rtm2 ety in
  let etm1 = eval_term (Emp (test_mode, D.zero)) ctm1 in
  let etm2 = eval_term (Emp (test_mode, D.zero)) ctm2 in
  match Equal.equal_at (Ctx.empty test_mode) etm1 etm2 ety with
  | Error _ -> raise (Failure "Unequal terms")
  | Ok () -> ()

let unequal_at (tm1 : string) (tm2 : string) (ty : string) : unit =
  Global.run @@ fun () ->
  let rty = parse_term ty in
  let rtm1 = parse_term tm1 in
  let rtm2 = parse_term tm2 in
  let cty = check_type rty in
  let ety = eval_term (Emp (test_mode, D.zero)) cty in
  let ctm1 = check_term rtm1 ety in
  let ctm2 = check_term rtm2 ety in
  let etm1 = eval_term (Emp (test_mode, D.zero)) ctm1 in
  let etm2 = eval_term (Emp (test_mode, D.zero)) ctm2 in
  match Equal.equal_at (Ctx.empty test_mode) etm1 etm2 ety with
  | Error _ -> ()
  | Ok () -> raise (Failure "Equal terms")

let print (tm : string) : unit =
  Global.run @@ fun () ->
  let rtm = parse_term tm in
  match rtm with
  | { value = Synth rtm; loc } ->
      let ctm, ety = synth Kinetic (Ctx.empty test_mode) { value = rtm; loc } in
      let etm = eval_term (Emp (test_mode, D.zero)) ctm in
      Readback.Displaying.run ~env:true @@ fun () ->
      let btm = readback_at Kinetic (Ctx.empty test_mode) etm ety in
      let utm = unparse Names.empty btm No.Interval.entire No.Interval.entire in
      PPrint.ToChannel.pretty 1.0 (Display.columns ()) stdout (pp_complete_term (Wrap utm) `None);
      print_newline ()
  | _ -> fatal (Nonsynthesizing "argument of print")

let run f =
  Lexer.Specials.run @@ fun () ->
  Parser.Unparse.install ();
  Unparse.MetaDefs.run_empty @@ fun () ->
  Display.run ~init:Display.default @@ fun () ->
  Annotate.run @@ fun () ->
  Readback.Displaying.run ~env:false @@ fun () ->
  Recursion.run @@ fun () ->
  Meta.run_owner @@ fun () ->
  Dim.Endpoints.set ~arity:2 ~refl_char:'e' ~refl_names:[ "refl"; "Id" ] ~internal:true ~hott:false;
  Reporter.run ~emit:Reporter.display
    ~mortal:(fun d ->
      Reporter.display d;
      raise (Failure "Fatal error"))
    ~fatal:(fun _ d ->
      Reporter.display d;
      raise (Failure "Fatal error"))
  @@ fun () ->
  Subtype.run @@ fun () ->
  Origin.run @@ fun () ->
  Builtins.install ();
  (* The universe notations are named after the modes, so they are created separately, after the mode theory, and added to the scope.  Here the mode has already been generated by Testutil.Testmode, so we only have to create and add the notations. *)
  Builtins.install_universes ();
  Builtins.enter_universes ();
  f ()

let gel_install () =
  def "Gel" "(A B : Type) (R : A → B → Type) → Id Type A B" "A B R ↦ sig a b ↦ ( ungel : R a b )"
