(* This file implements a javascript version of the main "executable" that can run in a browser, to be connected to xterm.js with js_of_ocaml. *)

open Js_of_ocaml
open Core
open Parser
open Top
module Pauser = Pauseable (String)

(* A buffer to catch stderr, for errors during loading the "extra startup" code. *)
let errbuf = Buffer.create 70
let () = Sys_js.set_channel_flusher stderr (fun str -> Buffer.add_string errbuf str)

let interact_js : string -> string =
 fun cmd ->
  (* A buffer to catch stdout, so we can return the output to JavaScript. *)
  let buf = Buffer.create 70 in
  Sys_js.set_channel_flusher stdout (fun str -> Buffer.add_string buf str);
  ( Reporter.run ~emit:(Reporter.display ~use_ansi:true ~output:stdout)
      ~mortal:(Reporter.display ~use_ansi:true ~output:stdout) ~fatal:(fun errs d ->
        Reporter.display ~use_ansi:true ~output:stdout
          (Reporter.not_all_silent "interactive command" errs d))
  @@ fun () ->
    match Command.parse_single cmd with
    | _, None -> ()
    | _, Some { value = cmd; _ } ->
        let _ = Execute.execute_command cmd in
        Global.notify_holes () );
  Out_channel.flush stdout;
  Buffer.contents buf

(* We interface with JavaScript by exporting an object called 'Narya' with methods. *)
let _ =
  Js.export "Narya"
    object%js
      (* The 'start' method gets things started by setting up the configuration flags and calling the initializer function. *)
      method start ar dir intr startup =
        (* Higher observational type theory, with its direction e, is always present; a different direction is added to it. *)
        if not (String.length dir > 0 && dir.[0] = 'e') then (
          set_parametric ();
          set_arity ar;
          set_refls dir;
          set_internal intr);
        inputs := Snoc (Emp, `String (Js.to_string startup));
        try
          let _ = Pauser.init ~use_ansi:true (fun () -> "") in
          Js.null
        with Top.Exit ->
          (* If executing the extra startup code raises an error, we catch that error in the error buffer and return it. *)
          Out_channel.flush stderr;
          Js.some (Js.string (Buffer.contents errbuf))

      (* To execute a new command, we continue the stored continuation and return its result. *)
      method execute cmd = Js.string (Pauser.next (fun () -> interact_js (Js.to_string cmd)))
    end
