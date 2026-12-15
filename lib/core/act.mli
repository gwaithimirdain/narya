open Dim
open Modal
open Reporter
open Value

type ('mode, 'cod, 'a, 'b) actor = {
  act : 'm 'n 'mu1 'mu2. 'a -> ('m, 'n) deg -> ('mode, 'mu1, 'mu2, 'cod) Modalcell.t -> 'b;
}

val act_cube :
  ('mode, 'cod, 'a, 'b) actor ->
  ('n, 'a) CubeOf.t ->
  ('m, 'n) deg ->
  ('mode, 'mu1, 'mu2, 'cod) Modalcell.t ->
  ('m, 'b) CubeOf.t

val act_cube_lazy :
  ('mode, 'cod, 'a, 'b) actor ->
  ('n, 'a) CubeOf.t ->
  ('m, 'n) deg ->
  ('mode, 'mu1, 'mu2, 'cod) Modalcell.t ->
  ('m, 'b Lazy.t) CubeOf.t

val act_value :
  ('mode, 's) value -> ('m, 'n) deg -> ('mode, 'mu1, 'mu2, 'cod) Modalcell.t -> ('mode, 's) value

val act_apps :
  ('hmode, 'mode, 'any, 'fail, kinetic) apps ->
  ('a, 'b) deg ->
  ('mode, 'mu1, 'mu2, 'cod) Modalcell.t ->
  any_deg * 'hmode Modalcell.cod2_wrapped * ('hmode, 'mode, 'any, 'fail, kinetic) apps

val act_normal :
  'mode normal -> ('a, 'b) deg -> ('mode, 'mu1, 'mu2, 'cod) Modalcell.t -> 'mode normal

val gact_ty :
  ?err:dim_err ->
  ('mode, kinetic) value option ->
  ('mode, kinetic) value ->
  ('a, 'b) deg ->
  ('mode, 'mu1, 'mu2, 'cod) Modalcell.t ->
  ('mode, kinetic) value

val act_ty :
  ?err:dim_err ->
  ('mode, kinetic) value ->
  ('mode, kinetic) value ->
  ('a, 'b) deg ->
  ('mode, 'mu1, 'mu2, 'cod) Modalcell.t ->
  ('mode, kinetic) value

val act_evaluation :
  ('mode, 's) evaluation ->
  ('m, 'n) deg ->
  ('mode, 'mu1, 'mu2, 'cod) Modalcell.t ->
  ('mode, 's) evaluation

val act_value_cube :
  ('a -> ('mode, 's) value) ->
  ('n, 'a) CubeOf.t ->
  ('m, 'n) deg ->
  ('mode, 'mu1, 'mu2, 'cod) Modalcell.t ->
  ('m, ('mode, 's) value) CubeOf.t

val act_lazy_eval :
  ('mode, 's) lazy_eval ->
  ('m, 'n) deg ->
  ('mode, 'mu1, 'mu2, 'cod) Modalcell.t ->
  ('mode, 's) lazy_eval

val field_lazy :
  ('src, 'f, 'mode) Modality.t ->
  ('src, 's) lazy_eval ->
  'i Field.t ->
  ('n, 't, 'i) insertion ->
  ('mode, 's) lazy_eval

val inst_of_apps :
  ('hmode, 'mode, 'any, live, 'energy) apps ->
  ('hmode, 'mode, noninst, live, 'energy) apps * 'mode normal TubeOf.any option

val push_stuck_spine :
  ('hmode, potential) head ->
  ('hmode, 'mode, 'any, live, potential) apps ->
  ('hmode, potential) head * ('hmode, 'mode, 'any, live, kinetic) apps
