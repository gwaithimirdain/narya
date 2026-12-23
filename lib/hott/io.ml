open Util
open Core
open Origin
open Parser

let marshal chan isfibrant_file fibrancy_file =
  Marshal.to_channel chan isfibrant_file [];
  Marshal.to_channel chan fibrancy_file [];
  Global.to_channel_origin chan Top [];
  Global.to_channel_origin chan (File isfibrant_file) [];
  Global.to_channel_origin chan (File fibrancy_file) [];
  Marshal.to_channel chan !Fibrancy.fields [];
  Marshal.to_channel chan !Fibrancy.id_fields [];
  Marshal.to_channel chan !Fibrancy_pi.fib_rtr [];
  Marshal.to_channel chan !Fibrancy.glue [];
  Scope.to_channel chan (Scope.get_visible ()) []

let unmarshal chan =
  let old_isfibrant_file = (Istream.unmarshal chan : File.t) in
  let old_fibrancy_file = (Istream.unmarshal chan : File.t) in
  (* The bootstrap files have the same identifiers in every run (see File.isfibrant_bootstrap), which the fibrancy data below relies on, since it isn't relinked. *)
  if old_isfibrant_file <> File.isfibrant_bootstrap || old_fibrancy_file <> File.fibrancy_bootstrap
  then Reporter.fatal (Anomaly "bootstrap files have unexpected identifiers");
  let f x = x in
  let _ = Global.from_istream_origin f chan Top in
  let _ = Global.from_istream_origin f chan (File File.isfibrant_bootstrap) in
  let _ = Global.from_istream_origin f chan (File File.fibrancy_bootstrap) in
  Fibrancy.fields := Istream.unmarshal chan;
  Fibrancy.id_fields := Istream.unmarshal chan;
  Fibrancy_pi.install (Istream.unmarshal chan);
  Fibrancy.glue := Istream.unmarshal chan;
  (* The names defined by the visible bootstrap file, which each source sees when it enters the type theory (see Top.enter_theory). *)
  Scope.from_istream chan f
