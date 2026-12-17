open Util
open Sdeg
open Perm

(* ********** Degeneracies ********** *)

(* Just as a face is a permutation followed by a strict face, a degeneracy is a strict degeneracy (see Sdeg) followed by a permutation.  This factorization is unique: the strict degeneracy records which generators of the domain survive, in order, while the permutation records the order in which they appear in the codomain.  Thus, as for faces, degeneracies can be compared by structural equality, and composed by a distributive law. *)

type (_, _) deg = Deg : ('m, 'k) sdeg * ('k, 'n) perm -> ('m, 'n) deg

let dom_deg : type m n. (m, n) deg -> m D.t = fun (Deg (s, _)) -> dom_sdeg s
let cod_deg : type m n. (m, n) deg -> n D.t = fun (Deg (_, p)) -> cod_perm p
let id_deg : type n. n D.t -> (n, n) deg = fun n -> Deg (id_sdeg n, id_perm n)

(* Every dimension is a degeneracy of zero. *)
let deg_zero : type a. a D.t -> (a, D.zero) deg = fun a -> Deg (sdeg_zero a, Zero)

(* Every permutation is a degeneracy, with no strict part. *)
let deg_of_perm : type m n. (m, n) perm -> (m, n) deg = fun p -> Deg (id_sdeg (dom_perm p), p)

(* Conversely, a degeneracy is a permutation exactly when its strict part is an identity. *)
let perm_of_deg : type m n. (m, n) deg -> (m, n) perm option =
 fun (Deg (s, p)) ->
  match is_id_sdeg s with
  | Some Eq -> Some p
  | None -> None

(* A degeneracy with zero domain also has zero codomain. *)
let deg_zero_dom : type n. (D.zero, n) deg -> (D.zero, n) Eq.t =
 fun (Deg (s, p)) ->
  let Zero = s in
  let Zero = p in
  Eq

(* Add to the codomain a new outermost generator, whose preimage is inserted at a specified place in the domain.  This was the Suc constructor of the older, unfactored, definition of degeneracies: the new generator survives, and it is outermost in the codomain, so the permutation grows by a Suc. *)
let deg_suc : type a b g asuc.
    (a, b) deg -> g D.G.t -> (a, g, asuc) D.insert -> (asuc, (b, g) D.suc) deg =
 fun (Deg (s, p)) g i ->
  let (Sdeg_insert (s, j)) = sdeg_insert s g i in
  Deg (s, Suc (p, g, j))

(* By "residual" of a degeneracy, given an element of its codomain, we mean the image of that element together with the degeneracy obtained by removing that element from the codomain and its image from the domain.  This inverts deg_suc. *)
type (_, _, _) deg_residual =
  | Residual : ('m, 'n) deg * 'g D.G.t * ('m, 'g, 'msuc) D.insert -> ('msuc, 'n, 'g) deg_residual

let deg_residual : type m n g npred.
    (m, n) deg -> (npred, g, n) D.insert -> (m, npred, g) deg_residual =
 fun (Deg (s, p)) k ->
  let (D.Residual (p, g, i)) = D.perm_residual p k in
  let (Sdeg_uninsert (s, j)) = sdeg_uninsert s i in
  Residual (Deg (s, p), g, j)

(* Dually, a "coresidual" of a degeneracy, given an element of its domain, is the coimage of that element, if any, together with the degeneracy obtained by removing that element from the domain and its coimage from the codomain.  The element has a coimage exactly when the strict part doesn't degenerate it. *)

(* The coresidual is indexed by the generator of the removed element, so that callers can see at the type level that the coimage has the same generator. *)
type (_, _, _) deg_coresidual =
  | Coresidual_zero : ('m, 'n) deg -> ('m, 'g, 'n) deg_coresidual
  | Coresidual_suc : ('m, 'n) deg * ('n, 'g, 'nsuc) D.insert -> ('m, 'g, 'nsuc) deg_coresidual

let deg_coresidual : type mpred g m n.
    (m, n) deg -> (mpred, g, m) D.insert -> (mpred, g, n) deg_coresidual =
 fun (Deg (s, p)) k ->
  match sdeg_coresidual s k with
  | Coresidual_degen s -> Coresidual_zero (Deg (s, p))
  | Coresidual_keep (s, i) ->
      let (D.Coresidual (p, j)) = D.perm_coresidual p i in
      Coresidual_suc (Deg (s, p), j)

(* Like deg_residual applied to the outermost generator of the codomain, but reporting only the numerical position of its preimage in the domain rather than an insertion of it.  Since nothing is moved, this needs no commutation. *)
type _ deg_residual_index = Residual_index : ('m, 'n) deg * int -> 'n deg_residual_index

let deg_residual_index : type m n g. (m, (n, g) D.suc) deg -> n deg_residual_index =
 fun (Deg (s, p)) ->
  let (D.Residual (p, _, i)) = D.perm_residual p Now in
  let (Sdeg_uninsert_index (s, k)) = sdeg_uninsert_index s i in
  Residual_index (Deg (s, p), k)

(* ********** Composition ********** *)

(* The distributive law: a permutation followed by a strict degeneracy is a strict degeneracy followed by a permutation.  The strict degeneracy peels the outermost generator of its domain, which the permutation's residual locates in *its* domain; the generator then survives or not in the new strict degeneracy according as it did in the old one. *)
let rec perm_sdeg : type a b c. (a, b) perm -> (b, c) sdeg -> (a, c) deg =
 fun p s ->
  match s with
  | Zero ->
      let Zero = p in
      Deg (Zero, Zero)
  | Suc (s, _) ->
      let (D.Residual (p, g, i)) = D.perm_residual p Now in
      let (Deg (t, q)) = perm_sdeg p s in
      let (Sdeg_insert (t, j)) = sdeg_insert t g i in
      Deg (t, Suc (q, g, j))
  | Degen (s, _) ->
      let (D.Residual (p, g, i)) = D.perm_residual p Now in
      let (Deg (t, q)) = perm_sdeg p s in
      Deg (sdeg_insert_degen t g i, q)

(* Hence degeneracies compose, exactly as faces do. *)
let comp_deg : type a b c. (b, c) deg -> (a, b) deg -> (a, c) deg =
 fun (Deg (a, b)) (Deg (c, d)) ->
  let (Deg (c', b')) = perm_sdeg d a in
  Deg (comp_sdeg c' c, comp_perm b b')

(* ********** Sums ********** *)

(* Extend a degeneracy by the identity on the right. *)
let deg_plus : type m n k mk nk.
    (m, n) deg -> (n, k, nk) D.plus -> (m, k, mk) D.plus -> (mk, nk) deg =
 fun (Deg (s, p)) nk mk ->
  let (Plus jk) = D.plus (D.plus_right nk) in
  Deg (sdeg_plus s jk mk, perm_plus p nk jk)

(* Extend the domain of a codegeneracy by a number of degenerate points, leaving the codomain fixed. *)
let deg_plus_dom : type m n k mk. (m, n) deg -> (m, k, mk) D.plus -> (mk, n) deg =
 fun (Deg (s, p)) mk -> Deg (sdeg_plus_dom s mk, p)

(* Add together two degeneracies. *)
let deg_plus_deg : type m n mn k l kl.
    (k, m) deg -> (m, n, mn) D.plus -> (k, l, kl) D.plus -> (l, n) deg -> (kl, mn) deg =
 fun (Deg (s1, p1)) mn kl (Deg (s2, p2)) ->
  let (Plus jj) = D.plus (dom_perm p2) in
  Deg (sdeg_plus_sdeg s1 jj kl s2, perm_plus_perm p1 mn jj p2)

(* Extend a degeneracy by the identity on the left. *)
let plus_deg : type m n mn l ml.
    m D.t -> (m, n, mn) D.plus -> (m, l, ml) D.plus -> (l, n) deg -> (ml, mn) deg =
 fun m mn ml s -> deg_plus_deg (id_deg m) mn ml s

(* The degeneracy (which is a permutation) that swaps two dimensions. *)
let swap_deg : type m n mn nm. (m, n, mn) D.plus -> (n, m, nm) D.plus -> (mn, nm) deg =
 fun mn nm -> deg_of_perm (perm_swap mn nm)

(* A degeneracy with codomain a sum of dimensions might decompose as a sum of a degeneracy and a permutation. *)
type (_, _, _) deg_perm_of_plus =
  | Deg_perm_of_plus :
      ('m, 'l, 'ml) D.plus * ('m, 'n) deg * ('l, 'k) perm
      -> ('ml, 'n, 'k) deg_perm_of_plus
  | None_deg_perm_of_plus : ('mk, 'n, 'k) deg_perm_of_plus

(* We walk the *domain* from the outside in rather than the codomain, taking one generator for each generator of 'k.  The decomposition exists just when each of those outermost generators survives with its image in the 'k part, and then that is the permutation.  Doing it this way needs no commutation: a coresidual only asks where a generator goes, without moving anything. *)
let rec deg_perm_of_plus : type ml n k nk.
    (n, k, nk) D.plus -> (ml, nk) deg -> (ml, n, k) deg_perm_of_plus =
 fun nk s ->
  match nk with
  | Zero -> Deg_perm_of_plus (Zero, s, id_perm D.zero)
  | Suc _ -> (
      match dom_deg s with
      | Word Zero -> None_deg_perm_of_plus
      | Word (Suc (_, g)) -> (
          match deg_coresidual s Now with
          (* If the outermost generator of the domain is degenerated, it can't belong to the permuted part. *)
          | Coresidual_zero _ -> None_deg_perm_of_plus
          | Coresidual_suc (s, i) -> (
              match D.insert_in_plus nk i with
              (* Nor can it, if its image lies in the 'n part. *)
              | Left _ -> None_deg_perm_of_plus
              | Right (i, nk) -> (
                  match deg_perm_of_plus nk s with
                  | None_deg_perm_of_plus -> None_deg_perm_of_plus
                  | Deg_perm_of_plus (mk, s, p) ->
                      Deg_perm_of_plus (Suc (mk, g), s, perm_with_extra p g i)))))

(* ********** Comparing degeneracies ********** *)

(* Check whether a degeneracy is an identity, identifying its domain and codomain if so. *)
let is_id_deg : type m n. (m, n) deg -> (m, n) Eq.t option =
 fun (Deg (s, p)) ->
  match (is_id_sdeg s, is_id_perm p) with
  | Some Eq, Eq -> Some Eq
  | _ -> None

(* A degeneracy of a positive dimension is still positive *)
let pos_deg : type m n. n D.pos -> (m, n) deg -> m D.pos =
 fun n (Deg (s, p)) -> sdeg_pos (perm_pos n p) s

(* Are two degeneracies exactly equal? *)
let deg_equal : type m n k l. (m, n) deg -> (k, l) deg -> unit option =
 fun s1 s2 ->
  match (D.compare (dom_deg s1) (dom_deg s2), D.compare (cod_deg s1) (cod_deg s2)) with
  | Eq, Eq ->
      (* Degeneracies with the same domain *and* codomain can be compared with simple structural equality. *)
      if s1 = s2 then Some () else None
  | _ -> None

(* Is one degeneracy, with greater codomain, an identity extension of another? *)
let deg_is_idext : type n l nl m k. (n, l, nl) D.plus -> (m, n) deg -> (k, nl) deg -> unit option =
 fun nl s1 s2 ->
  let (Plus ml) = D.plus (D.plus_right nl) in
  deg_equal (deg_plus s1 nl ml) s2

(* We consider two degeneracies "equivalent" if they differ by an identity extension on the right (i.e. post-whiskering with an identity). *)
let deg_equiv : type m n k l. (m, n) deg -> (k, l) deg -> unit option =
 fun s1 s2 ->
  match D.trichotomy (cod_deg s1) (cod_deg s2) with
  | Eq -> deg_equal s1 s2
  | Lt nl -> deg_is_idext nl s1 s2
  | Gt nl -> deg_is_idext nl s2 s1
  | Incomparable -> None

(* ********** Variable degeneracies ********** *)

type _ deg_of = Of : ('m, 'n) deg -> 'n deg_of
type _ deg_of_plus = Of : ('n, 'k, 'nk) D.plus * ('m, 'nk) deg -> 'n deg_of_plus

let comp_deg_of_plus : type m n. (m, n) deg -> m deg_of_plus -> n deg_of_plus =
 fun s2 (Of (mk, s1)) ->
  let (Plus nk) = D.plus (D.plus_right mk) in
  let s2k = deg_plus s2 nk mk in
  Of (nk, comp_deg s2k s1)

type (_, _) deg_extending =
  | DegExt : ('k, 'j, 'kj) D.plus * ('n, 'i, 'ni) D.plus * ('kj, 'ni) deg -> ('k, 'n) deg_extending

let comp_deg_extending : type m n l k. (m, n) deg -> (k, l) deg -> (k, n) deg_extending =
 fun a b ->
  (* let k = dom_deg b in *)
  let l = cod_deg b in
  let m = dom_deg a in
  (* let n = cod_deg a in *)
  let (Pushout (mi, lj)) = D.pushout m l in
  let (Plus kj) = D.plus (Word lj) in
  let (Plus ni) = D.plus (Word mi) in
  DegExt (kj, ni, comp_deg (deg_plus a ni mi) (deg_plus b lj kj))

type any_deg = Any_deg : ('m, 'n) deg -> any_deg

(* ******************** Printing and parsing ******************** *)

(* A degeneracy is represented by a list of positive integers and strings.  The integers give a permutation of the codomain, and the strings are endpoint-denoting characters indicating where degeneracies are inserted in the domain.  Thus the length of the list is equal to the length of the domain. *)

(* The letters of the directions in a dimension, listed from the innermost (last) one, which is the order in which positions are counted by insertions. *)
let rec letters_of_dim : type a. a D.t -> string list = function
  | Word Zero -> []
  | Word (Suc (a, g)) -> String.make 1 (Dir.letter g) :: letters_of_dim (Word a)

let rec strings_of_deg : type a b. int -> (a, b) deg -> string list =
 fun i s ->
  match D.compare_zero (cod_deg s) with
  | Zero -> letters_of_dim (dom_deg s)
  | Pos (Pos _) ->
      let (Residual_index (s, k)) = deg_residual_index s in
      List_extra.insert k (string_of_int i) (strings_of_deg (i + 1) s)

let string_of_deg : type a b. (a, b) deg -> string =
 fun s -> String.concat (if D.length (cod_deg s) > 9 then "-" else "") (strings_of_deg 1 s)

type _ deg_to = To : ('m, 'n) deg -> 'm deg_to

(* ********** Degeneracies as written by the user ********** *)

(* A degeneracy is written as a list of positive integers and letters, one for each direction of its domain, starting with the last one.  The integers give a permutation of the codomain, numbering its directions from the last one, and the letters name the directions that are degenerated.  The directions of the numbered positions are those of the corresponding directions of the codomain, which are determined only when we know what the degeneracy is acting on, so we store the parsed list and interpret it later. *)

type spec_entry = Num of int | Dirn of Dir.wrapped
type deg_spec = spec_entry list

(* The number of directions of the domain and the codomain of a degeneracy specification. *)
let spec_dom_length (spec : deg_spec) = List.length spec

let spec_cod_length (spec : deg_spec) =
  List.length
    (List.filter
       (function
         | Num _ -> true
         | Dirn _ -> false)
       spec)

(* A specification with no numbers degenerates a zero-dimensional thing, and determines its domain. *)
let spec_is_zero (spec : deg_spec) = spec_cod_length spec = 0

(* A specification with no letters is a permutation. *)
let spec_is_perm (spec : deg_spec) = spec_cod_length spec = spec_dom_length spec

(* The degenerated directions of a specification. *)
let spec_degenerated (spec : deg_spec) : D.wrapped =
  List.fold_right
    (fun x (D.Wrap w) ->
      match x with
      | Num _ -> D.Wrap w
      | Dirn (Wrap g) -> D.Wrap (D.suc w g))
    spec (D.Wrap D.zero)

(* Whether a Bwv of entries consists of the letters of the directions of a dimension, in order. *)
let rec dirs_match : type n a. n D.t -> (spec_entry, a) Bwv.t -> bool =
 fun n xs ->
  match (n, xs) with
  | Word Zero, Emp -> true
  | Word (Suc (n, g)), Snoc (xs, Dirn (Wrap h)) -> (
      match Dir.compare g h with
      | Eq -> dirs_match (Word n) xs
      | Neq -> false)
  | _ -> false

(* Given the domain n of a degeneracy and its entries, construct it.  The Bwv and n must have the same length. *)
let rec deg_of_entries : type n a. n D.t -> (spec_entry, a) Bwv.t -> int -> n deg_to option =
 fun n xs i ->
  let open Monad.Ops (Monad.Maybe) in
  (* If we have removed all the numbers, only letters are left, and they must name the remaining directions of the domain. *)
  let finished () = if dirs_match n xs then Some (To (deg_zero n)) else None in
  (* We find where the expected number of the *codomain* occurs and remove it, remembering its index to supply to Suc.  If we don't find it, then we must have removed all the numbers. *)
  match xs with
  | Emp -> finished ()
  | Snoc _ -> (
      match Bwv.find_remove (Num i) xs with
      | None -> finished ()
      | Some (xs, j) -> (
          match n with
          | Word Zero -> None
          | Word (Suc (n_pred, _)) -> (
              let* (Into (g, j_idx)) = D.insert_of_int n (N.int_of_index j) in
              let* (To s) = deg_of_entries (Word n_pred) xs (i + 1) in
              match D.compare (D.uninsert j_idx n) (dom_deg s) with
              | Eq -> return (To (deg_suc s g j_idx))
              | Neq -> None)))

(* The entries as a Bwv whose top is the first entry, which corresponds to the last direction of the domain. *)
let bwv_of_spec (spec : deg_spec) : spec_entry Bwv.wrapped =
  List.fold_right (fun x (Bwv.Wrap l) -> Bwv.Wrap (Snoc (l, x))) spec (Wrap Emp)

(* The prefix of a dimension of a given length, if it has that many directions. *)
let prefix : type c. c D.t -> int -> D.wrapped option =
 fun c k ->
  let rec drop : type c. c D.t -> int -> D.wrapped =
   fun c n ->
    match c with
    | Word (Suc (c, _)) when n > 0 -> drop (Word c) (n - 1)
    | _ -> Wrap c in
  let len = D.length c in
  if len < k then None else Some (drop c (len - k))

(* The i-th direction of a dimension, counting from 1 at the last one. *)
let rec nth_last : type c. c D.t -> int -> Dir.wrapped option =
 fun c i ->
  match c with
  | Word Zero -> None
  | Word (Suc (c, g)) -> if i = 1 then Some (Wrap g) else nth_last (Word c) (i - 1)

(* What a specification needs of a dimension that it can't be interpreted against: either a dimension that that one must factor through (if it is known), or a number of directions that it must have at least. *)
type needed_dim = Needed_dim : 'a D.t -> needed_dim | Needed_count : int -> needed_dim
type spec_result = Resolved of any_deg | Unsatisfied of needed_dim

(* The domain of a specification, where the directions of its numbered positions are those of the same positions in a given dimension of the same length. *)
let spec_dom_in : type d. deg_spec -> d D.t -> D.wrapped =
 fun spec d ->
  let rec go : type d. spec_entry list -> d D.t -> D.wrapped =
   fun spec d ->
    match (spec, d) with
    | [], _ -> Wrap D.zero
    | x :: xs, Word (Suc (d', h)) -> (
        let (Wrap rest) = go xs (Word d') in
        match x with
        | Num _ -> Wrap (D.suc rest h)
        | Dirn (Wrap g) -> Wrap (D.suc rest g))
    | _ :: _, Word Zero -> Wrap D.zero in
  go spec d

(* Interpret a specification whose domain is the prefix of a given dimension, such as the dimension of a type it is being checked against. *)
let deg_of_spec_dom : type d. deg_spec -> d D.t -> spec_result =
 fun spec d ->
  let len = spec_dom_length spec in
  let unsatisfied (d : D.wrapped option) =
    match (spec_degenerated spec, d) with
    (* With no numbered positions, the domain is determined by the letters. *)
    | Wrap needed, _ when spec_is_zero spec -> Unsatisfied (Needed_dim needed)
    | _, Some (Wrap d) ->
        let (Wrap needed) = spec_dom_in spec d in
        Unsatisfied (Needed_dim needed)
    | _, None -> Unsatisfied (Needed_count len) in
  match prefix d len with
  | None -> unsatisfied None
  | Some (Wrap d) -> (
      let (Wrap xs) = bwv_of_spec spec in
      match deg_of_entries d xs 1 with
      | Some (To s) -> Resolved (Any_deg s)
      | None -> unsatisfied (Some (Wrap d)))

(* Interpret a specification whose codomain is the prefix of a given dimension, such as the dimension of a term it acts on.  The directions of the numbered positions of its domain are those of the corresponding positions of the codomain. *)
let deg_of_spec_cod : type c. deg_spec -> c D.t -> spec_result =
 fun spec c ->
  match prefix c (spec_cod_length spec) with
  | None -> Unsatisfied (Needed_count (spec_cod_length spec))
  | Some (Wrap c) -> (
      let rec dom : spec_entry list -> D.wrapped option = function
        | [] -> Some (Wrap D.zero)
        | x :: xs -> (
            match
              ( dom xs,
                match x with
                | Num i -> nth_last c i
                | Dirn g -> Some g )
            with
            | Some (Wrap d), Some (Wrap g) -> Some (Wrap (D.suc d g))
            | _ -> None) in
      match dom spec with
      | Some (Wrap d) -> (
          let (Wrap xs) = bwv_of_spec spec in
          match deg_of_entries d xs 1 with
          | Some (To s) -> Resolved (Any_deg s)
          | None -> Unsatisfied (Needed_count (spec_cod_length spec)))
      | None -> Unsatisfied (Needed_count (spec_cod_length spec)))

(* Interpret a specification with no numbers on its own. *)
let deg_of_spec : deg_spec -> any_deg option =
 fun spec ->
  if spec_is_zero spec then
    match deg_of_spec_cod spec D.zero with
    | Resolved s -> Some s
    | Unsatisfied _ -> None
  else None

(* A list of positive integers and strings is represented by a single string that either concatenates them, if the integers are all <10 and the strings are all 1-character, or concatenates them with '-' between otherwise.  There is no confusion because if a degeneracy consists of a single number, that number can only be 1, so a multi-digit string must be concatenated.  The numbers must be exactly those from 1 to the length of the codomain, and the letters must name directions. *)
let deg_spec_of_string : string -> deg_spec option =
 fun str ->
  let strs =
    if String.contains str '-' then String.split_on_char '-' str
    else String.fold_right (fun c s -> String.make 1 c :: s) str [] in
  let entry x =
    match int_of_string_opt x with
    | Some i -> Some (Num i)
    | None ->
        if String.length x = 1 then Option.map (fun g -> Dirn g) (Dir.of_letter x.[0]) else None
  in
  let entries = List.filter_map entry strs in
  if List.length entries <> List.length strs then None
  else
    let nums =
      List.sort compare
        (List.filter_map
           (function
             | Num i -> Some i
             | Dirn _ -> None)
           entries) in
    if nums = List.init (List.length nums) (fun i -> i + 1) then Some entries else None

(* A degeneracy is "locking" if it has degenerate external directions. *)
let rec locking_dims : type d. d D.t -> bool = function
  | Word Zero -> false
  | Word (Suc (d, g)) -> (not (Dir.internal g)) || locking_dims (Word d)

let locking : type a b. (a, b) deg -> bool =
 fun (Deg (s, _)) ->
  let (Wrap d) = sdeg_degenerated s in
  locking_dims d

(* The word of dimensions degenerated by a degeneracy: those inserted into its domain that are not images of the codomain, i.e. the word at its base.  This is functorial: the degenerated word of a composite is the concatenation (up to permutation) of the degenerated words of the factors, and permutations degenerate nothing. *)
let degenerated_dims : type a b. (a, b) deg -> D.wrapped = fun (Deg (s, _)) -> sdeg_degenerated s
