(* This module should not be opened, but used qualified. *)

open Bwd
open Util
open Modal
open Tctx
open Reporter
open Term
open Printable
open Origin

(* The global environment of constants and definition-local metavariables. *)

(* Each global constant either is an axiom or has a definition (a case tree).  The latter includes canonical types.  *)
type 'mode definition_args = {
  mode : 'mode Mode.t;
  ty : ('mode, 'mode emp, kinetic) term;
  tm : [ `Axiom | `Defined of ('mode, 'mode emp, potential) term ];
  (* The edges out of the constant in the occurrence graph (see Recursion), once its definition has been checked; until then, it is unknown. *)
  recursion : Recursion.summary option;
}

type definition = Definition : 'mode definition_args -> definition

(* The versioned global table of defined constants. *)
let constants : (definition, Code.t) Result.t Constant.Table.t = Constant.Table.make ()

(* Global metavariables have only a definition (or an error indicating that they can't be correctly accessed, such as if typechecking failed earlier). *)
module Metatable = Meta.Table.Make (struct
  type ('x, 'mode, 'a, 'b, 's) t = (('mode, 'a, 'b, 's) Metadef.t, Code.t) Result.t
end)

module Holetable = Meta.Table.Make (struct
  type ('x, 'mode, 'a, 'b, 's) t = ('mode, 'a, 'b, 's) Metadef.hole
end)

(* The versioned global tables for metavariables (including holes) and for special hole data. *)
let metas : unit Metatable.t = Metatable.make ()
let holes : unit Holetable.t = Holetable.make ()

(* Caches of evaluated values (e.g. the cache of evaluated constants in Norm) must be invalidated whenever the meaning of an existing constant or metavariable could change, since evaluation reads the global state.  (Additions of fresh constants and metavariables couldn't affect previously cached values, but we invalidate on them too, for safety; they are rare.)  Time-travel (undo and rewind) is not handled by these hooks; caches should be stored in an Origin.Versioned to deal with that. *)
let invalidators : (unit -> unit) list ref = ref []

(* Register a callback to be invoked whenever the global state of constants or metavariables is mutated, so that caches of evaluated values can be invalidated.  (Time-travel is not signaled by these callbacks; caches should be stored in an Origin.Versioned to deal with that.) *)
let register_invalidator f = invalidators := f :: !invalidators
let invalidate () = List.iter (fun f -> f ()) !invalidators

(* Invalidating wrappers around the primitive mutations of the constant and metavariable tables.  All modifications of those tables should go through these. *)
let consttable_add c v =
  invalidate ();
  Constant.Table.add c v constants

let metatable_add m v =
  invalidate ();
  Metatable.add m v metas

(* Look up a constant. *)
let find_const c =
  match Constant.Table.find_opt c constants with
  | Some (Ok d) -> d
  | Some (Error e) -> fatal e
  | None -> fatal (Undefined_constant (PConstant c))

(* The edges out of an entity in the occurrence graph, if they are known: not if it is still being checked, or is an unsolved hole, or is erroneous. *)
let find_summary : Recursion.entity -> Recursion.summary option = function
  | Const c -> (
      match Constant.Table.find_opt c constants with
      | Some (Ok (Definition { recursion; _ })) -> recursion
      | _ -> None)
  | Meta (Wrap m) -> (
      match Metatable.find_opt m metas with
      | Some (Ok { tm = `Defined _; recursion; _ }) -> recursion
      | _ -> None)

(* Similarly, look up a metavariable. *)
let find_meta m =
  match Metatable.find_opt m metas with
  | Some (Ok d) -> d
  | Some (Error e) -> fatal e
  | None -> fatal (Anomaly ("undefined metavariable: " ^ Meta.name m))

(* The name of a metavariable, using the owner and local name stored in its definition, if it has one. *)
let meta_name : type mode a b s.
    ?owner_name:(Constant.t -> string) -> (mode, a, b, s) Meta.t -> string =
 fun ?owner_name m ->
  match Metatable.find_opt m metas with
  | Some (Ok { owner; local; _ }) -> Meta.name ?owner_name ?owner ?local m
  | _ -> Meta.name ?owner_name m

(* Run a callback with the same owner as a given metavariable, such as a hole being solved, so that the metavariables created by the callback have that owner. *)
let with_owner_of : type mode a b s x. (mode, a, b, s) Meta.t -> (unit -> x) -> x =
 fun m f -> Meta.with_owner_opt (find_meta m).owner f

(* Combine all the data for a hole, to return them when looked up. *)
type find_hole =
  | Found_hole : {
      meta : ('mode, 'a, 'b, 's) Meta.t;
      instant : Instant.t;
      termctx : ('mode, 'a, 'b) termctx;
      ty : ('mode, 'b, kinetic) term;
      status : ('mode, 'b, 's) Status.status;
      vars : (string option, 'a) Bwv.t;
      li : No.interval;
      ri : No.interval;
      stops : Raw.hole_stops;
      beingdefined : unit Constant.Map.t;
    }
      -> find_hole

(* Subroutine for returning those data. *)
let return_hole : type mode a b s.
    (mode, a, b, s) Meta.t ->
    ((mode, a, b, s) Metadef.t, Code.t) Result.t ->
    (mode, a, b, s) Metadef.hole option ->
    find_hole option =
 fun meta def hole ->
  match (def, hole) with
  | Ok { tm = `Undefined; termctx; ty; _ }, Some { status; vars; li; ri; stops; beingdefined } -> (
      match Meta.origin meta with
      | Instant instant ->
          Some
            (Found_hole { meta; instant; termctx; ty; status; vars; li; ri; stops; beingdefined })
      | _ -> fatal (Anomaly "timeless hole"))
  | Error e, _ -> fatal e
  | _ -> None

let find_hole i =
  let open Monad.Ops (Monad.Maybe) in
  match
    let* (Hole (meta, def)) = Metatable.find_hole_opt i metas in
    let hole = Holetable.find_opt meta holes in
    return_hole meta def hole
  with
  | Some found -> found
  | None -> fatal (No_such_hole i)

let all_holes () =
  Metatable.fold
    {
      fold =
        (fun m v hs ->
          match return_hole m v (Holetable.find_opt m holes) with
          | Some h -> Bwd.Snoc (hs, h)
          | None -> hs);
    }
    metas Emp

(* Marshal and unmarshal the constants and metavariables pertaining to a single file.  We ignore the "current" data because that is only relevant during typechecking commands, whereas this comes at the end of typechecking a whole file.  We do NOT marshal the "holes" table because compiled files can't contain holes, and holedata potentially contains functional values. *)

let to_channel_origin chan origin flags =
  Constant.Table.to_channel_origin chan origin constants flags;
  Metatable.to_channel_origin chan origin metas flags

let link_definition f (Definition { mode; ty; tm; recursion }) =
  let ty = Link.term f ty in
  let tm =
    match tm with
    | `Axiom -> `Axiom
    | `Defined tm -> `Defined (Link.term f tm) in
  let recursion = Option.map (Link.recursion_summary f) recursion in
  Definition { mode; ty; tm; recursion }

type origin_entry =
  (definition, Code.t) Result.t Constant.Table.origin_entry * unit Metatable.origin_entry

let find_file i = (Constant.Table.find_file i constants, Metatable.find_file i metas)

let add_file i (c, m) =
  invalidate ();
  Constant.Table.add_file i c constants;
  Metatable.add_file i m metas

(* Returns the new file data for constants and metas. *)
let from_istream_origin f chan i =
  invalidate ();
  (* NB in a tuple (a,b), OCaml executes b before a!  But we have to unmarshal the constants before the metas, because that's the order we marshaled them in, so we control the order of execution with let.  *)
  let cs = Constant.Table.from_istream_origin chan (Result.map (link_definition f)) i constants in
  let ms =
    Metatable.from_istream_origin chan
      {
        map =
          (fun _ df ->
            match df with
            | Ok df -> Ok (Link.metadef f df)
            | Error e -> Error e);
      }
      i metas in
  (cs, ms)

(* Add a new constant.  Only works on the current origin. *)
let add c d = consttable_add c (Ok d)

(* Set the definition of an already-defined constant.  Only works on the current origin. *)
let set : type mode.
    Constant.t ->
    mode Mode.t ->
    ?recursion:Recursion.summary ->
    (mode, mode emp, potential) term ->
    unit =
 fun c m ?recursion tm ->
  match Constant.Table.find_opt c constants with
  | Some (Ok (Definition { mode; ty; tm = _; recursion = _ })) -> (
      match Mode.compare mode m with
      | Eq ->
          let tm = `Defined tm in
          consttable_add c (Ok (Definition { mode; tm; ty; recursion }))
      | Neq -> fatal (Anomaly "Global.set: mode mismatch"))
  | _ -> fatal (Anomaly "Global.set: constant not defined")

(* Replace the edges out of an entity in the occurrence graph, once its occurrences have been resolved (see Recursion).  We only replace edges that have already been stored, so as not to give any to an entity whose definition failed. *)
let set_recursion : Recursion.entity -> Recursion.summary -> unit =
 fun e s ->
  match e with
  | Const c -> (
      match Constant.Table.find_opt c constants with
      | Some (Ok (Definition ({ recursion = Some _; _ } as d))) ->
          consttable_add c (Ok (Definition { d with recursion = Some s }))
      | _ -> ())
  | Meta (Wrap m) -> (
      match Metatable.find_opt m metas with
      | Some (Ok ({ recursion = Some _; _ } as d)) ->
          metatable_add m (Ok { d with recursion = Some s })
      | _ -> ())

(* Add a new constant, but make it an error to access it. *)
let add_error c e = consttable_add c (Error e)

(* Add a new Global metavariable (e.g. local let-definition) to the new metas associated to the current command.  Its owner is the current one, and its local name, if any, should have been computed with Meta.local_name when it was created. *)
let add_meta ?local m ~termctx ~ty ~tm ~energy =
  let tm = (tm :> [ `Defined of ('mode, 'b, 's) term | `Axiom | `Undefined ]) in
  metatable_add m
    (Ok { tm; termctx; ty; energy; recursion = None; owner = Meta.current_owner (); local })

let add_meta_error m e = metatable_add m (Error e)

(* Set the definition of a Global metavariable, required to already exist but not be defined.  The optional ?recursion argument records the edges out of it in the occurrence graph (see Recursion). *)
let set_meta m ?termctx ?recursion tm =
  match Metatable.find_opt m metas with
  | Some (Ok d) ->
      let d = Metadef.define ?recursion tm d in
      let d =
        match termctx with
        | Some termctx -> { d with termctx }
        | None -> d in
      metatable_add m (Ok d)
  | _ -> fatal (Anomaly "Global.set_meta: metavariable not defined")

(* Count all the unsolved holes, from all origins. *)
let unsolved_holes () =
  Metatable.fold
    {
      fold =
        (fun _ v count ->
          match v with
          | Ok { tm = `Undefined; _ } -> count + 1
          | _ -> count);
    }
    metas 0

(* Count only the unsolved holes from the current origin. *)
let current_unsolved_holes () =
  Metatable.fold_current
    {
      fold =
        (fun _ v count ->
          match v with
          | Ok { tm = `Undefined; _ } -> count + 1
          | _ -> count);
    }
    metas 0

(* Notify the user about how many unsolved holes there are. *)
let notify_holes () =
  let n = unsolved_holes () in
  if n > 0 then Reporter.emit (Open_holes n)

(* Since holes are not allowed inside all commands, we need to keep track of whether we're in a command that allows holes and check for it.  We also record all the holes *created* by the current command in a separate list so they can be reported to the user.  We use a Speculable mutable state for this, since speculative typechecking could create holes that we want to discard if it fails. *)

type hole = { meta : Meta.wrapped; printable : printable; startpos : int; endpos : int }
type current_command = { holes_allowed : (unit, string) Result.t; current_holes : hole Bwd.t }

let current_command : current_command Speculable.t =
  Speculable.make { holes_allowed = Error "run"; current_holes = Emp }

(* At successful completion of a command, notify the user of generated holes.  Use make_msg to show the number of holes, and also emit the holes separately to be shown in the goals buffer.  This is a subroutine of run_command and friends, below. *)
let end_command (offset, make_msg) =
  (* If the command had any errors, it will fail, so its holes won't exist; thus we don't display either the message about the command or the hole goals. *)
  let failed = moribund () in
  if not failed then
    Option.iter emit (make_msg (Bwd.length (Speculable.get current_command).current_holes));
  Mbwd.miter
    (fun [ ({ meta = Meta.Wrap m; printable; _ } : hole) ] ->
      (* We intentionally do not "locate" this emission, since we want to display only the hole context and type, not its location in the source. *)
      if not failed then emit (Hole (Meta.name m, printable)))
    [ (Speculable.get current_command).current_holes ];
  ( offset,
    Bwd_extra.to_list_map
      (fun ({ meta = Wrap meta; startpos; endpos; _ } : hole) ->
        (Meta.hole_number meta, startpos, endpos))
      (Speculable.get current_command).current_holes )

(* Run a command.  If it reports any errors, even if it returns, it fails with a silent fatal error.  This has to happen inside the Origin command functions, so that in interactive mode they undo its effects, such as definitions with failed parts or partially failed hole solutions. *)
let in_command init f =
  Reporter.failing_on_errors ~why:"command" @@ fun () ->
  (* A command can run other commands, as when an import loads a file, so afterwards we restore the state of the command that was running before. *)
  let old = Speculable.get current_command in
  Speculable.set current_command init;
  Fun.protect ~finally:(fun () -> Speculable.set current_command old) @@ fun () ->
  end_command (f ())

(* The different versions correspond to the Origin command functions that they call. *)

let run_command ~holes_allowed f =
  Origin.do_command @@ fun () -> in_command { holes_allowed; current_holes = Emp } f

(* The holes created by a command that is then undone are discarded with it, so although their goals are emitted, we don't return them: the caller must not treat them as holes that can be solved. *)
let run_command_then_undo ~holes_allowed f =
  let offset, _ =
    Origin.do_command_then_undo @@ fun () -> in_command { holes_allowed; current_holes = Emp } f
  in
  (offset, [])

let rewind_command ~holes_allowed instant f =
  Origin.rewind_command instant @@ fun () -> in_command { holes_allowed; current_holes = Emp } f

let rewind_command_then_undo ~holes_allowed instant f =
  let offset, _ =
    Origin.rewind_command_then_undo instant @@ fun () ->
    in_command { holes_allowed; current_holes = Emp } f in
  (offset, [])

(* For white box testing *)
let run f =
  Speculable.set current_command { holes_allowed = Error "run"; current_holes = Emp };
  f ()

(* Add a new hole. *)
let add_hole m loc ~vars ~termctx ~ty ~status ~li ~ri ~stops =
  match (Origin.holes_allowed (), (Speculable.get current_command).holes_allowed) with
  | Error where, _ ->
      fatal
        (No_holes_allowed (where :> [ `Command of string | `File of string | `Other of string ]))
  | _, Error msg -> fatal (No_holes_allowed (`Command msg))
  | Ok (), Ok () ->
      metatable_add m
        (Ok
           {
             tm = `Undefined;
             termctx;
             ty;
             energy = Status.energy status;
             recursion = None;
             owner = Meta.current_owner ();
             local = None;
           });
      Holetable.add m
        { status; vars; li; ri; stops; beingdefined = Recursion.beingdefined () }
        holes;
      let s, e = Asai.Range.split loc in
      Speculable.set current_command
        {
          (Speculable.get current_command) with
          current_holes =
            Snoc
              ( (Speculable.get current_command).current_holes,
                {
                  meta = Wrap m;
                  printable = PHole (Origin.current (), vars, termctx, ty);
                  startpos = s.offset;
                  endpos = e.offset;
                } );
        }

(* Temporarily set the value of a constant to execute a callback, and restore it afterwards. *)
let with_definition : type mode a.
    Constant.t ->
    mode Mode.t ->
    [ `Axiom | `Defined of (mode, mode emp, potential) term ] ->
    (unit -> a) ->
    a =
 fun c m tm f ->
  match Constant.Table.find_opt c constants with
  | Some (Ok (Definition { mode; ty; recursion; _ }) as old) -> (
      match Mode.compare mode m with
      | Eq ->
          consttable_add c (Ok (Definition { mode; ty; tm; recursion }));
          Fun.protect ~finally:(fun () -> consttable_add c old) f
      | Neq -> fatal (Anomaly "Global.set: mode mismatch"))
  | Some (Error _ as old) ->
      (* If the constant is currently unusable, we just retain that state. *)
      Fun.protect ~finally:(fun () -> consttable_add c old) f
  | _ -> fatal (Anomaly "missing definition in with_definition")

(* Similarly, temporarily set the value of a global metavariable, which could be either permanent or current. *)
let with_meta_definition m tm f =
  match Metatable.find_opt m metas with
  | Some (Ok olddf as old) ->
      metatable_add m (Ok (Metadef.define tm olddf));
      Fun.protect ~finally:(fun () -> metatable_add m old) f
  | Some (Error _ as old) ->
      (* If the metavariable is currently unusable, we just retain that state. *)
      Fun.protect ~finally:(fun () -> metatable_add m old) f
  | None ->
      (* If the metavariable isn't found, that means that when we created it we didn't have a type for it.  That, in turn, means that the user doesn't have a name for it, since the metavariable is only bound to a user name in a "let rec".  So we don't need to do anything. *)
      f ()
