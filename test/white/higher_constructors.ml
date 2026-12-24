open Dim

(* Check the dimension arithmetic of higher constructors of datatypes: how an insertion for a constructor application interacts with faces, degeneracies, and the partial bijections that label the branches of a match. *)

let str = string_of_deg
let checks = ref 0
let bad = ref 0

let expect name b =
  incr checks;
  if not b then (
    incr bad;
    if !bad < 20 then Printf.printf "FAIL %s\n%!" name)

(* A: evaluating a match at a constructor agrees with how its branch rebinds the discriminee. *)
let test_a : type k n i. k D.t -> n D.t -> i D.t -> unit =
 fun k n i ->
  let (Plus kn) = D.plus n in
  let knd = D.plus_out k kn in
  Seq.iter
    (fun (Ins_of ins) ->
      match D.compare (cod_right_ins ins) i with
      | Neq -> ()
      | Eq ->
          let (Unplus_ins (nsh, rhi, mtr, ts)) = unplus_ins k kn ins in
          let r = cod_right_ins mtr and t = cod_left_ins mtr in
          let (Plus tr) = D.plus r in
          let (Plus tr_n) = D.plus n in
          let d1 = deg_plus (deg_of_ins_plus mtr tr) tr_n kn in
          let (Plus rn) = D.plus n in
          let t_rn = D.plus_assocr tr rn tr_n in
          let ins2 = ins_plus_of_pbij nsh rhi rn in
          let (Plus si) = D.plus i in
          let (Plus t_si) = D.plus (D.plus_out (cod_left_ins ins2) si) in
          let d2 = plus_deg t t_si t_rn (deg_of_ins_plus ins2 si) in
          let ts_i = D.plus_assocl ts si t_si in
          let lhs = comp_deg d2 d1 in
          let rhs = deg_of_ins_plus ins ts_i in
          expect "A" (str lhs = str rhs))
    (all_ins_of knd)

(* All degeneracies out of m *)
let all_degs : type m. m D.t -> m deg_to Seq.t =
 fun m ->
  Seq.map
    (fun (Ins_of ins) : m deg_to ->
      let a = cod_left_ins ins and b = cod_right_ins ins in
      let (Plus ab) = D.plus b in
      To (comp_deg (deg_plus (deg_zero a) (D.zero_plus b) ab) (deg_of_ins_plus ins ab)))
    (all_ins_of m)

(* B: constructor values are closed under degeneracies; and acting on the environment of a match selects the same branch, acting on the result by the corresponding degeneracy. *)
let test_b : type k' k n i. k' D.t -> k D.t -> n D.t -> i D.t -> unit =
 fun k' k n i ->
  let (Plus kn) = D.plus n in
  let (Plus kn') = D.plus n in
  let knd = D.plus_out k kn in
  Seq.iter
    (fun (To d) ->
      match D.compare (cod_deg d) k with
      | Neq -> ()
      | Eq ->
          Seq.iter
            (fun (Ins_of ins) ->
              match D.compare (cod_right_ins ins) i with
              | Neq -> ()
              | Eq ->
                  let dn = deg_plus d kn kn' in
                  let (Insfact_comp (fc, ins')) = insfact_comp ins dn in
                  let (Plus si) = D.plus i in
                  let (Plus si') = D.plus i in
                  expect "B1"
                    (str (comp_deg (deg_plus fc si si') (deg_of_ins_plus ins' si'))
                    = str (comp_deg (deg_of_ins_plus ins si) dn));
                  let (Unplus_ins (a, b, mtr, ts)) = unplus_ins k kn ins in
                  let (Unplus_ins (a', b', mtr', ts')) = unplus_ins k' kn' ins' in
                  expect "B2" (strings_of_pbij (Pbij (a, b)) = strings_of_pbij (Pbij (a', b')));
                  (* k' -> t'+r -> t+r is k' -> k -> t+r, where fc = (t'->t)+s' *)
                  let (Insfact_comp (g, mtr'')) = insfact_comp mtr d in
                  expect "B3" (string_of_ins mtr'' = string_of_ins mtr');
                  let (Plus gs) = D.plus (D.plus_right ts) in
                  expect "B4" (str (deg_plus g ts gs) = str fc))
            (all_ins_of knd))
    (all_degs k')

(* C: in every datatype dimension, the faces of a constructor c.ins are exactly either c with the lifted insertion (faces of the result dimension) or faces of its declared boundary. *)
let test_c : type e. e D.t -> unit =
 fun e ->
  Seq.iter
    (fun (Ins_of ins) ->
      let s = cod_left_ins ins and i = cod_right_ins ins in
      let (Plus si) = D.plus i in
      let lifted = Hashtbl.create 10 in
      CubeOf.iter_faces s
        {
          it =
            (fun fs ->
              let (Sface_lift_ins (ins', f)) = sface_lift_ins fs ins in
              Hashtbl.add lifted (SFace_of f) ();
              let (Op (fd, fc)) = deg_sface (deg_of_ins_plus ins si) f in
              let (SFace_of_plus (pq, fs', fi)) = sface_of_plus si fd in
              expect "C1" (Option.is_some (is_id_sface fi));
              expect "C2" (string_of_sface fs' = string_of_sface fs);
              ignore pq;
              let (To d') = deg_of_ins ins' in
              expect "C3" (str d' = str fc));
        };
      CubeOf.iter_faces e
        {
          it =
            (fun f ->
              let (Op (fd, _)) = deg_sface (deg_of_ins_plus ins si) f in
              let (SFace_of_plus (_, _, fi)) = sface_of_plus si fd in
              expect "C4" (Option.is_some (is_id_sface fi) = Hashtbl.mem lifted (SFace_of f)));
        })
    (all_ins_of e)

let () =
  let direction l letter = ({ Dir.letter; names = []; internal = true; discrete = false }, l) in
  Dir.set ~hott:`On [ direction 2 'p'; direction 1 'q' ];
  let dim s = if s = "" then Any D.zero else Option.get (dim_of_string s) in
  let gens = [ "e"; "p"; "q" ] in
  let extend ws = List.concat_map (fun w -> List.map (fun g -> w ^ g) gens) ws in
  let w1 = "" :: gens in
  let w2 = w1 @ extend gens in
  let w3 = w2 @ extend (extend gens) in
  let each ws f = List.iter (fun w -> f (dim w)) ws in
  each w2 (fun (Any k) -> each w2 (fun (Any n) -> each w2 (fun (Any i) -> test_a k n i)));
  each w2 (fun (Any k') ->
      each w1 (fun (Any k) -> each w2 (fun (Any n) -> each w2 (fun (Any i) -> test_b k' k n i))));
  each w3 (fun (Any e) -> test_c e);
  assert (!checks > 0 && !bad = 0)
