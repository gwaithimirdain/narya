(* Generating the part of the bootstrap that concerns an added direction of parametricity.

   The bootstrap files contain markers {` direction NAME `}, which are ordinary comments, so the bootstrap of higher observational type theory alone ignores them.  The bootstrap of a theory with added directions replaces each marker by the corresponding parts for each of them.  A direction, say p, is referred to by its letter in the degeneracies X^^(p), since it may have no reflexivity names; its lemmas are named dirp_*, and the 'id' field of its fibrancy idp.

   No part mentions two added directions at once, so a theory's bootstrap is assembled from these parts for each of its directions.  Each part is a copy of the corresponding part for the direction e of higher observational type theory, with Id and refl replaced by the degeneracy of the direction, sym by the permutation exchanging the two outermost directions, and the identity types and boundaries of arity 2 by those of arity n. *)

let sp = String.concat " "

(* An instantiation of a type of the added direction at a boundary, which is written as a single dot if the arity is zero. *)
let inst xs = if xs = [] then "." else sp xs
let ap hd xs = hd ^ " " ^ inst xs

(* A lambda binding some variables, which may be none. *)
let lam xs body = if xs = [] then body else sp xs ^ " ↦ " ^ body

(* A pi-type over a telescope of binders, which may be empty. *)
let pis binders cod = if binders = [] then cod else sp binders ^ " → " ^ cod

let parts (letter : char) (n : int) : (string * string) list =
  let l = String.make 1 letter in
  (* A degeneracy in the direction, by its letter, of an atomic or parenthesized term. *)
  let br x = x ^ "^^(" ^ l ^ ")" in
  (* The names of the lemmas, and the 'id' field, of the direction. *)
  let nm x = "dir" ^ l ^ "_" ^ x in
  let idf = "id" ^ l in
  let idclause = "| ." ^ idf ^ "." ^ l ^ " ↦ " in
  let range = List.init n Fun.id in
  let bnd f = List.map f range in
  let t = string_of_int n in
  (* The variables v0 ... v(n-1), and the top one vn. *)
  let vs v = bnd (fun i -> v ^ string_of_int i) in
  let vt v = v ^ t in
  let vall v = vs v @ [ vt v ] in
  (* The faces v.0 ... v.(n-1) of a cube variable, and its top face v.n. *)
  let fs v = bnd (fun i -> v ^ "." ^ string_of_int i) in
  let ft v = v ^ "." ^ t in
  let fall v = fs v @ [ ft v ] in
  let typebinders v = if n = 0 then [] else [ "(" ^ sp (vs v) ^ " : Type)" ] in
  let pairs f = List.concat (bnd f) in
  let isfibrant =
    "| x ."
    ^ idf
    ^ "."
    ^ l
    ^ "\n  : "
    ^ pis
        (bnd (fun i -> Printf.sprintf "(x%d : A.%d)" i i))
        ("isFibrant (" ^ ap (ft "A") (vs "x") ^ ")") in
  let eq =
    let p_args =
      pairs (fun i -> [ Printf.sprintf "x%d" i; Printf.sprintf "y%d" i; Printf.sprintf "q%d" i ])
    in
    let fam_of v =
      if n = 0 then "(" ^ ap (vt v) [] ^ ")" else "(" ^ lam (vs "z") (ap (vt v) (vs "z")) ^ ")"
    in
    "def "
    ^ nm "eq_trr"
    ^ "\n  : "
    ^ pis
        (typebinders "A"
        @ [ "(P : " ^ String.concat "" (List.map (fun a -> a ^ " → ") (vs "A")) ^ "Type)" ]
        @ bnd (fun i -> Printf.sprintf "(x%d y%d : A%d) (q%d : eq A%d x%d y%d)" i i i i i i i)
        @ [ "(p : " ^ sp ("P" :: vs "x") ^ ")" ])
        (sp ("P" :: vs "y"))
    ^ "\n  ≔ "
    ^ lam
        (vs "A" @ [ "P" ] @ p_args @ [ "p" ])
        (if n = 0 then "p"
         else
           "match "
           ^ String.concat ", " (vs "q")
           ^ " [ "
           ^ String.concat ", " (bnd (fun _ -> "rfl."))
           ^ " ↦ p ]")
    ^ "\n\ndef "
    ^ nm "eq"
    ^ "\n  : "
    ^ pis
        (typebinders "A"
        @ [ "(" ^ vt "A" ^ " : " ^ br "Type" ^ " " ^ inst (vs "A") ^ ")" ]
        @ bnd (fun i -> Printf.sprintf "(x%d : A%d)" i i)
        @ [ "(" ^ vt "x" ^ " : " ^ ap (vt "A") (vs "x") ^ ")" ]
        @ bnd (fun i -> Printf.sprintf "(y%d : A%d)" i i)
        @ [ "(" ^ vt "y" ^ " : " ^ ap (vt "A") (vs "y") ^ ")" ]
        @ bnd (fun i -> Printf.sprintf "(q%d : eq A%d x%d y%d)" i i i i)
        @ [
            "("
            ^ vt "q"
            ^ " : "
            ^ br "eq"
            ^ " "
            ^ vt "A"
            ^ " "
            ^ vt "x"
            ^ " "
            ^ vt "y"
            ^ " "
            ^ inst (vs "q")
            ^ ")";
          ])
        ("eq ("
        ^ ap (vt "A") (vs "y")
        ^ ") ("
        ^ sp ((nm "eq_trr" :: vs "A") @ [ fam_of "A" ] @ p_args @ [ vt "x" ])
        ^ ") "
        ^ vt "y")
    ^ "\n  ≔ "
    ^ lam (vall "A" @ vall "x" @ vall "y" @ vall "q") ("match " ^ vt "q" ^ " [ rfl. ⤇ rfl. ]") in
  let rtr =
    let fam_of v =
      if n = 0 then "(" ^ ap (vt v) [] ^ ")" else "(" ^ lam (vs "z") (ap (vt v) (vs "z")) ^ ")"
    in
    "def "
    ^ nm "rtr"
    ^ "\n  : "
    ^ pis
        (typebinders "A"
        @ [ "(" ^ vt "A" ^ " : " ^ br "Type" ^ " " ^ inst (vs "A") ^ ")" ]
        @ typebinders "B"
        @ [ "(" ^ vt "B" ^ " : " ^ br "Type" ^ " " ^ inst (vs "B") ^ ")" ]
        @ bnd (fun i -> Printf.sprintf "(e%d : rtr A%d B%d)" i i i)
        @ [
            "("
            ^ vt "e"
            ^ " : "
            ^ br "rtr"
            ^ " "
            ^ vt "A"
            ^ " "
            ^ vt "B"
            ^ " "
            ^ inst (vs "e")
            ^ ")";
          ]
        @ bnd (fun i -> Printf.sprintf "(b%d : B%d)" i i))
        ("rtr ("
        ^ ap (vt "A") (bnd (fun i -> Printf.sprintf "(e%d .fro b%d)" i i))
        ^ ") ("
        ^ ap (vt "B") (vs "b")
        ^ ")")
    ^ "\n  ≔ "
    ^ lam
        (vall "A" @ vall "B" @ vall "e" @ vs "b")
        ("(\n  to ≔ a ↦\n    "
        ^ sp
            ((nm "eq_trr" :: vs "B")
            @ [ fam_of "B" ]
            @ pairs (fun i ->
                [
                  Printf.sprintf "(e%d .to (e%d .fro b%d))" i i i;
                  Printf.sprintf "b%d" i;
                  Printf.sprintf "(e%d .to_fro b%d)" i i;
                ])
            @ [ "(" ^ vt "e" ^ " .to a)" ])
        ^ ",\n  fro ≔ b ↦ "
        ^ vt "e"
        ^ " .fro b,\n  to_fro ≔ b ↦\n    "
        ^ sp
            ((nm "eq" :: vall "B")
            @ bnd (fun i -> Printf.sprintf "(e%d .to (e%d .fro b%d))" i i i)
            @ [ "(" ^ vt "e" ^ " .to (" ^ vt "e" ^ " .fro b))" ]
            @ vs "b"
            @ [ "b" ]
            @ bnd (fun i -> Printf.sprintf "(e%d .to_fro b%d)" i i)
            @ [ "(" ^ vt "e" ^ " .to_fro b)" ])
        ^ ")") in
  let fib_rtr =
    idclause
    ^ lam (vs "b")
        ("\n    fib_rtr ("
        ^ ap (ft "A") (bnd (fun i -> Printf.sprintf "(e.%d .fro b%d)" i i))
        ^ ") ("
        ^ ap (ft "B") (vs "b")
        ^ ")\n      ("
        ^ sp ((nm "rtr" :: fall "A") @ fall "B" @ fall "e" @ vs "b")
        ^ ")") in
  let pi_former = "((X Y ↦ (x : X) → Y x) : (X : Type) → (X → Type) → Type)" in
  let pi_rtr =
    "def "
    ^ nm "pi_rtr"
    ^ "\n  : "
    ^ pis
        (typebinders "A"
        @ [ "(" ^ vt "A" ^ " : " ^ br "Type" ^ " " ^ inst (vs "A") ^ ")" ]
        @ bnd (fun i -> Printf.sprintf "(B%d : A%d → Type)" i i)
        @ [
            "("
            ^ vt "B"
            ^ "\n    : "
            ^ br pi_former
            ^ " "
            ^ vt "A"
            ^ "\n        "
            ^ sp (bnd (fun _ -> "{_ ↦ Type}") @ [ "(_ ⤇ " ^ br "Type" ^ ")"; inst (vs "B") ])
            ^ ")";
          ]
        @ bnd (fun i -> Printf.sprintf "(f%d : (a%d : A%d) → B%d a%d)" i i i i i))
        ("rtr\n        ("
        ^ pis
            (bnd (fun i -> Printf.sprintf "(a%d : A%d)" i i)
            @ [ "(" ^ vt "a" ^ " : " ^ ap (vt "A") (vs "a") ^ ")" ])
            (ap (vt "B" ^ " " ^ vt "a") (bnd (fun i -> Printf.sprintf "(f%d a%d)" i i)))
        ^ ")\n        ("
        ^ br pi_former
        ^ " "
        ^ vt "A"
        ^ " "
        ^ vt "B"
        ^ " "
        ^ inst (vs "f")
        ^ ")")
    ^ "\n  ≔ "
    ^ lam
        (vall "A" @ vall "B" @ vs "f")
        ("(\n  to ≔ f ↦ a ⤇ "
        ^ sp ("f" :: fall "a")
        ^ ",\n  fro ≔ g ↦ "
        ^ lam (vall "a") ("g " ^ vt "a")
        ^ ",\n  to_fro ≔ _ ↦ rfl.)") in
  let fib_pi =
    idclause
    ^ lam (vs "f")
        ("\n    fib_rtr\n      ("
        ^ pis
            (bnd (fun i -> Printf.sprintf "(a%d : A.%d)" i i)
            @ [ "(" ^ vt "a" ^ " : " ^ ap (ft "A") (vs "a") ^ ")" ])
            (ap (ft "B" ^ " " ^ vt "a") (bnd (fun i -> Printf.sprintf "(f%d a%d)" i i)))
        ^ ")\n      ("
        ^ br pi_former
        ^ " "
        ^ ft "A"
        ^ " "
        ^ ft "B"
        ^ " "
        ^ inst (vs "f")
        ^ ")\n      ("
        ^ sp ((nm "pi_rtr" :: fall "A") @ fall "B" @ vs "f")
        ^ ")") in
  let is11 =
    (* One of the two sides of the 1-1 correspondence, the right one if right is true.  On the right, the given element is a of A and the contractible type is that of b in B with r : R a b, on the left the other way around. *)
    let side right =
      let a, b, b_ty, contr =
        if right then ("a", "b", "B", ".contrr") else ("b", "a", "A", ".contrl") in
      let y = if right then "y" else "x" in
      let rel_arg i yi =
        if right then Printf.sprintf "R%d a%d %s" i i yi else Printf.sprintf "R%d %s b%d" i yi i
      in
      let r_top ytop =
        if right then ap (vt "R" ^ " " ^ vt "a" ^ " " ^ ytop) (vs "z")
        else ap (vt "R" ^ " " ^ ytop ^ " " ^ vt "b") (vs "z") in
      let s_ty =
        pis
          (bnd (fun i -> Printf.sprintf "(%s%d : %s%d)" y i b_ty i))
          (String.concat "" (bnd (fun i -> rel_arg i (y ^ string_of_int i) ^ " → ")) ^ "Type") in
      let s_def =
        lam (vs y @ vs "z") ("Σ (" ^ ap (vt b_ty) (vs y) ^ ") (" ^ vt y ^ " ↦ " ^ r_top (vt y) ^ ")")
      in
      let primes =
        String.concat ""
          (bnd (fun i ->
               Printf.sprintf "    let %s%d' : %s%d ≔ re%d %s %s%d .center .fst in\n" b i b_ty i i
                 contr a i))
        ^ String.concat ""
            (bnd (fun i ->
                 Printf.sprintf "    let r%d' : %s ≔ re%d %s %s%d .center .snd in\n" i
                   (if right then Printf.sprintf "R%d a%d b%d'" i i i
                    else Printf.sprintf "R%d a%d' b%d" i i i)
                   i contr a i)) in
      let paths =
        String.concat ""
          (bnd (fun i ->
               Printf.sprintf
                 "    let p%d : Id %s%d %s%d %s%d' ≔ re%d %s %s%d .contract (%s%d, r%d) .fst in\n" i
                 b_ty i b i b i i contr a i b i i))
        ^ String.concat ""
            (bnd (fun i ->
                 Printf.sprintf "    let q%d : %s ≔ re%d %s %s%d .contract (%s%d, r%d) .snd in\n" i
                   (if right then Printf.sprintf "Id (R%d a%d) p%d r%d r%d'" i i i i i
                    else Printf.sprintf "Id R%d p%d (refl b%d) r%d r%d'" i i i i i)
                   i contr a i b i i)) in
      let reflS = sp ([ "refl"; "S" ] @ vs "p" @ vs "q") in
      Printf.sprintf "%s ≔ %s ↦\n" (String.sub contr 1 (String.length contr - 1)) (vt a)
      ^ "    let S : "
      ^ s_ty
      ^ "\n      ≔ "
      ^ s_def
      ^ " in\n"
      ^ primes
      ^ "    let u : "
      ^ sp ("S" :: (List.map (fun v -> v ^ "'") (vs b) @ List.map (fun v -> v ^ "'") (vs "r")))
      ^ " ≔ ("
      ^ "re"
      ^ t
      ^ " "
      ^ contr
      ^ " "
      ^ vt a
      ^ " .center .fst, re"
      ^ t
      ^ " "
      ^ contr
      ^ " "
      ^ vt a
      ^ " .center .snd) in\n"
      ^ paths
      ^ "    ("
      ^ reflS
      ^ " .trl u,\n     v ↦\n       let w ≔ re"
      ^ t
      ^ " "
      ^ contr
      ^ " "
      ^ vt a
      ^ " .contract "
      ^ sp (bnd (fun i -> Printf.sprintf "{(%s%d, r%d)}" b i i) @ [ "(v .fst, v .snd)" ])
      ^ " in\n       "
      ^ sp
          ([ "S⁽ᵉᵉ⁾" ]
          @ bnd (fun i -> Printf.sprintf "(sym (refl p%d))" i)
          @ bnd (fun i -> Printf.sprintf "(sym (refl q%d))" i)
          @ [
              "{v}";
              "{u}";
              "(w⁽²¹⁾ .fst, w⁽²¹⁾ .snd)";
              "(" ^ reflS ^ " .liftl u)";
              ".trl";
              "(refl u)";
            ])
      ^ ")" in
    "def "
    ^ nm "is11"
    ^ " "
    ^ sp
        (typebinders "A"
        @ [ "(" ^ vt "A" ^ " : " ^ br "Type" ^ " " ^ inst (vs "A") ^ ")" ]
        @ typebinders "B"
        @ [ "(" ^ vt "B" ^ " : " ^ br "Type" ^ " " ^ inst (vs "B") ^ ")" ]
        @ bnd (fun i ->
            Printf.sprintf "(R%d : A%d → B%d → Type) (re%d : is11 A%d B%d R%d)" i i i i i i i)
        @ [
            "("
            ^ vt "R"
            ^ " : "
            ^ br "((X Y ↦ (X → Y → Type)) : (X Y : Type) → Type)"
            ^ " "
            ^ vt "A"
            ^ " "
            ^ vt "B"
            ^ " "
            ^ inst (vs "R")
            ^ ")";
            "("
            ^ vt "re"
            ^ " : "
            ^ br "is11"
            ^ " "
            ^ vt "A"
            ^ " "
            ^ vt "B"
            ^ " "
            ^ vt "R"
            ^ " "
            ^ inst (vs "re")
            ^ ")";
          ]
        @ bnd (fun i -> Printf.sprintf "(a%d : A%d)" i i)
        @ bnd (fun i -> Printf.sprintf "(b%d : B%d)" i i)
        @ bnd (fun i -> Printf.sprintf "(r%d : R%d a%d b%d)" i i i i))
    ^ "\n  : is11 ("
    ^ ap (vt "A") (vs "a")
    ^ ") ("
    ^ ap (vt "B") (vs "b")
    ^ ") ("
    ^ vt "a"
    ^ " "
    ^ vt "b"
    ^ " ↦ "
    ^ ap (vt "R" ^ " " ^ vt "a" ^ " " ^ vt "b") (vs "r")
    ^ ")\n  ≔ (\n  "
    ^ side true
    ^ ",\n  "
    ^ side false
    ^ ")" in
  let fib_any = idclause ^ lam (vs "x") ("fib_any (" ^ ap (ft "A") (vs "x") ^ ")") in
  (* The clause of pre_univalence, and of fib_glue which pastes in pre_univalence, for a family of types g.  The other arguments are the faces re of the evidence that R is 1-1, the i'th r pulled back to R, and the retraction from the pulled-back R to the transpose of g. *)
  let univalence g re pull retract =
    let ab = vt "a" ^ " " ^ vt "b" in
    let pulled = bnd pull in
    idclause
    ^ lam
        (pairs (fun i ->
             [ Printf.sprintf "{a%d}" i; Printf.sprintf "{b%d}" i; Printf.sprintf "r%d" i ]))
        ("\n    pre_univalence ("
        ^ ap (ft "A") (vs "a")
        ^ ") ("
        ^ ap (ft "B") (vs "b")
        ^ ")\n      ("
        ^ ap ("(" ^ g ^ ")⁽²¹⁾") (vs "r")
        ^ ")\n      ("
        ^ ab
        ^ " ↦ "
        ^ ap (ft "R" ^ " " ^ ab) pulled
        ^ ")\n      ("
        ^ sp
            ((nm "is11" :: fall "A")
            @ fall "B"
            @ pairs (fun i -> [ Printf.sprintf "R.%d" i; re i ])
            @ [ ft "R"; re n ]
            @ vs "a"
            @ vs "b"
            @ pulled)
        ^ ")\n      ("
        ^ ab
        ^ " ↦ "
        ^ retract
        ^ ")") in
  let pre_univalence =
    let ab = vt "a" ^ " " ^ vt "b" in
    let pull i = Printf.sprintf "(e.%d a%d b%d .fro r%d)" i i i i in
    (* The faces of one of the families R, G, e at the given endpoints. *)
    let at v =
      bnd (fun i -> Printf.sprintf "(%s.%d a%d b%d)" v i i i) @ [ "(" ^ ft v ^ " " ^ ab ^ ")" ]
    in
    univalence (ft "G")
      (fun i -> Printf.sprintf "Re.%d" i)
      pull
      ("\n       rtr_comp ("
      ^ ap (ft "R" ^ " " ^ ab) (bnd pull)
      ^ ")\n         ("
      ^ ap (ft "G" ^ " " ^ ab) (vs "r")
      ^ ") ("
      ^ ap ("(" ^ ft "G" ^ ")⁽²¹⁾") (vs "r")
      ^ " "
      ^ ab
      ^ ")\n         ("
      ^ sp ((nm "rtr" :: at "R") @ at "G" @ at "e" @ vs "r")
      ^ ")\n         (x ↦ x⁽²¹⁾, x ↦ x⁽²¹⁾, _ ↦ rfl.)") in
  let fib_glue =
    let args i =
      sp
        (List.map
           (fun a -> Printf.sprintf "%s.%d" a i)
           [ "A"; "B"; "R"; "trr"; "liftr"; "utrr"; "uliftr"; "trl"; "liftl"; "utrl"; "uliftl" ])
    in
    univalence
      (br "glue" ^ " " ^ args n)
      (fun i -> "(" ^ (if i = n then br "glue_is11" else "glue_is11") ^ " " ^ args i ^ ")")
      (fun i -> Printf.sprintf "(r%d .unglue)" i)
      "(x ↦ (x,)⁽²¹⁾, y ↦ y⁽²¹⁾ .unglue, _ ↦ rfl.)" in
  [
    ("isfibrant", isfibrant);
    ("eq", eq);
    ("rtr", rtr);
    ("fib_rtr", fib_rtr);
    ("pi_rtr", pi_rtr);
    ("fib_pi", fib_pi);
    ("is11", is11);
    ("fib_any", fib_any);
    ("pre_univalence", pre_univalence);
    ("fib_glue", fib_glue);
  ]

(* Replace each marker in a bootstrap file by the parts for some added directions of parametricity, given by their letters and arities. *)
let fill (dirs : (char * int) list) (text : string) : string =
  let parts = List.map (fun (letter, n) -> parts letter n) dirs in
  let re = Str.regexp "{` direction \\([a-z_0-9]+\\) `}" in
  Str.global_substitute re
    (fun s ->
      let name = Str.matched_group 1 s in
      String.concat "\n\n"
        (List.map
           (fun parts ->
             match List.assoc_opt name parts with
             | Some part -> part
             | None -> failwith ("unknown bootstrap marker: " ^ name))
           parts))
    text

(* The constants defined by some bootstrap source. *)
let defined (text : string) : string list =
  let re = Str.regexp "^def \\([^ :(\n]+\\)" in
  let rec go pos acc =
    match Str.search_forward re text pos with
    | exception Not_found -> acc
    | p -> go (p + 1) (Str.matched_group 1 text :: acc) in
  go 0 []

(* The bootstrap of a mode of a mode theory with several modes, which is that of Type with Type replaced by the mode's universe and each of the constants defined by the bootstrap, c, renamed M.c, where M is the name of the mode (even if it is Type).  These names are recognized as whole identifiers, perhaps followed by a degeneracy, but not as parts of other identifiers or as fields. *)
let at_mode (defined : string list) (mode : string) (text : string) : string =
  (* Longest first, so that eq.trr is renamed as a whole rather than as eq. *)
  let names =
    List.sort_uniq (fun x y -> compare (String.length y, y) (String.length x, x)) ("Type" :: defined)
  in
  let rename n = if n = "Type" then mode else mode ^ "." ^ n in
  let len = String.length text in
  let starts_ok i = i = 0 || String.contains " \n\t([{" text.[i - 1] in
  let ends_ok i =
    i = len || String.contains " \n\t)]},^" text.[i] || (i + 3 <= len && String.sub text i 3 = "⁽")
  in
  let buf = Buffer.create (len + 1024) in
  let rec go i =
    if i < len then
      match
        if starts_ok i then
          List.find_opt
            (fun n ->
              let k = String.length n in
              i + k <= len && String.sub text i k = n && ends_ok (i + k))
            names
        else None
      with
      | Some n ->
          Buffer.add_string buf (rename n);
          go (i + String.length n)
      | None ->
          Buffer.add_char buf text.[i];
          go (i + 1) in
  go 0;
  Buffer.contents buf
