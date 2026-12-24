(* This module should not be imported, but used qualified (including its constructor names for printable). *)

open Bwd
open Dim
open Util
open Modal
open Reporter
open Format
open Value
open Term
open Raw

(* Functions to dump a partial direct representation of various kinds of syntax, avoiding the machinery of readback, unparsing, etc. that's needed for ordinary pretty-printing.  Intended only for debugging. *)

type printable +=
  | Val : ('mode, 's) value -> printable
  | DeepVal : ('mode, 's) value * int -> printable
  | Head : ('mode, 's) head -> printable
  | Binder : ('mode, 'modality, 'dom, 'b, 's) binder -> printable
  | Term : ('mode, 'b, 's) term -> printable
  | Tel : ('mode, 'a, 'b, 'ab) Telescope.t -> printable
  | Env : ('mode, 'n, 'b) Value.env -> printable
  | DeepEnv : ('mode, 'n, 'b) Value.env * int -> printable
  | Check : 'a check -> printable
  | Apps : ('hmode, 'mode, 'any, 'fail, kinetic) apps -> printable
  | Entry : ('dom, 'modality, 'mode, 'x, 'n, 'b, 'bb) Ctx.entry -> printable
  | OrderedCtx : ('mode, 'a, 'b) Ctx.Ordered.t -> printable
  | Ctx : ('mode, 'a, 'b) Ctx.t -> printable

(* The dump functions were written using Format, but printable has now been changed to use PPrint instead.  To put off updating the dump functions to PPrint, we wrap the old versions in a module, and then at the end wrap them in functions that convert them to strings and make those into PPrint.documents. *)

module F = struct
  let dim : formatter -> 'a D.t -> unit = fun ppf d -> fprintf ppf "%s" (string_of_dim d)

  let tubeof : type k n nk a.
      (formatter -> a -> unit) -> formatter -> (k, n, nk, a) TubeOf.t -> unit =
   fun pp ppf args ->
    fprintf ppf "(";
    let started = ref false in
    TubeOf.miter
      {
        it =
          (fun s [ x ] ->
            if !started then fprintf ppf ", ";
            started := true;
            fprintf ppf "%s ≔ %a" (string_of_sface (sface_of_tface s)) pp x);
      }
      [ args ];
    fprintf ppf ")"

  let cubeof : type n a. (formatter -> a -> unit) -> formatter -> (n, a) CubeOf.t -> unit =
   fun pp ppf args ->
    fprintf ppf "(";
    let started = ref false in
    CubeOf.miter
      {
        it =
          (fun _ [ x ] ->
            if !started then fprintf ppf ", ";
            started := true;
            pp ppf x);
      }
      [ args ];
    fprintf ppf ")"

  let rec dvalue : type mode s. int -> formatter -> (mode, s) value -> unit =
   fun depth ppf v ->
    match v with
    | Neu { head = h; args = a; value = _; ty } ->
        if depth > 0 then
          fprintf ppf "Neu (%a, %a, %a)" neu_head h apps a (dvalue (depth - 1)) (Lazy.force ty)
        else fprintf ppf "Neu (%a, %a, ?)" neu_head h apps a
    | Lam (x, _, body) -> fprintf ppf "Lam (?^%s, %a)" (string_of_dim (dim_variables x)) binder body
    | Struct { fields = f; ins; _ } ->
        let n = cod_left_ins ins in
        fprintf ppf "Struct %s (%a)" (string_of_dim n) (fields depth n) f
    | Constr (c, d, args) ->
        fprintf ppf "Constr (%s, %a, (%a))" (Constr.to_string c) dim (dom_ins d)
          (pp_print_list
             ~pp_sep:(fun ppf () -> pp_print_string ppf ", ")
             (fun ppf (Value.Modal (_, c)) -> value ppf (CubeOf.find_top c)))
          args
    | Canonical ic -> fprintf ppf "Canonical %a" inst_canonical ic

  and value : type mode s. formatter -> (mode, s) value -> unit = fun ppf v -> dvalue 0 ppf v
  and normal : type mode. formatter -> mode normal -> unit = fun ppf x -> value ppf x.tm

  and fields : type mode s n et.
      int -> n D.t -> formatter -> (mode * n * s * et) Value.StructfieldAbwd.t -> unit =
   fun depth n ppf -> function
    | Emp -> fprintf ppf "Emp"
    | Snoc (flds, Entry (f, Lower (_, v, l))) ->
        fprintf ppf "%a <: " (fields depth n) flds;
        lazy_field depth ppf f "" v l
    | Snoc (flds, Entry (f, Higher (lazy { vals; _ }))) ->
        fprintf ppf "%a <: " (fields depth n) flds;
        InsmapOf.miter n
          {
            it =
              (fun p [ x ] ->
                match x with
                | None -> fprintf ppf "None"
                | Some v -> lazy_field depth ppf f (string_of_ins p) v `Labeled);
          }
          [ vals ]

  and lazy_field : type mode s i.
      int ->
      formatter ->
      i Field.t ->
      string ->
      (mode, s) lazy_eval ->
      [ `Labeled | `Unlabeled ] ->
      unit =
   fun depth ppf f p v l ->
    let l =
      match l with
      | `Unlabeled -> "`Unlabeled"
      | `Labeled -> "`Labeled" in
    if depth > 0 then
      fprintf ppf "(%s%s, %a, %s)" (Field.to_string f) p
        (evaluation (depth - 1))
        (View.force_eval v) l
    else
      match !v with
      | Ready v -> fprintf ppf "(%s%s, %a, %s)" (Field.to_string f) p (evaluation 0) v l
      | Deferred_eval (e, tm, ins, cell) ->
          fprintf ppf "(%s%s, Deferred_eval (?(%s), %a, %s(%s), %s), %s)"
            (string_of_dim (dim_env e))
            (Field.to_string f) p term tm (string_of_ins ins)
            (string_of_dim (dom_ins ins))
            (Modalcell.to_string cell) l
      | _ -> fprintf ppf "(%s%s, %a, %s)" (Field.to_string f) p (lazy_eval 0) v l

  and lazy_eval : type mode s. int -> formatter -> (mode, s) lazy_eval -> unit =
   fun depth ppf v ->
    if depth > 0 then (evaluation (depth - 1)) ppf (View.force_eval v)
    else
      match !v with
      | Ready v -> (evaluation (depth - 1)) ppf v
      | Deferred_eval _ -> fprintf ppf "(Deferred_eval)"
      | Deferred _ -> fprintf ppf "(Deferred)"
      | Applied (inner, Apps e) -> fprintf ppf "Applied (%a, %a)" (lazy_eval 0) inner apps_entry e
      | Applied (inner, Action (s, c)) ->
          fprintf ppf "Acted (%a, %s, %s)" (lazy_eval 0) inner (string_of_deg s)
            (Modalcell.to_string c)

  and evaluation : type mode s. int -> formatter -> (mode, s) evaluation -> unit =
   fun depth ppf v ->
    match v with
    | Unrealized None -> fprintf ppf "Unrealized"
    | Unrealized (Some _) -> fprintf ppf "Unrealized(stuck)"
    | Realize v -> fprintf ppf "Realize (%a)" (dvalue depth) v
    | Val v -> fprintf ppf "Val (%a)" (dvalue depth) v

  and apps : type hmode mode any fail. formatter -> (hmode, mode, any, fail, kinetic) apps -> unit =
   fun ppf args ->
    match args with
    | Emp -> fprintf ppf "Emp"
    | Snoc (rest, e) -> fprintf ppf "%a <: %a" apps rest apps_entry e

  (* TODO: display the outer insertion *)
  and apps_entry : type mode1 mode2 any inst.
      formatter -> (mode1, mode2, any, inst) apps_entry -> unit =
   fun ppf e ->
    match e with
    | Arg (_, xs, _) -> cubeof normal ppf xs
    | Field (_, fld, plus, ins) -> (
        (* 'ins' is an *outer* insertion, not the field insertion.  The field insertion has been pushed inside and become the 'plus'. *)
        (* Intrinsic dimension *)
        let i = D.plus_right plus in
        (* result dimension *)
        let t = cod_left_ins ins in
        (* Total use dimension *)
        let n = D.plus_out t plus in
        match D.compare_zero i with
        | Zero -> fprintf ppf ".%s(%s)" (Field.to_string fld) (string_of_dim n)
        | Pos _ ->
            fprintf ppf ".%s%s(%s)" (Field.to_string fld)
              (string_of_ins (ins_of_plus t plus))
              (string_of_dim n))
    | Inst (d, args) -> fprintf ppf "Inst (%a, %a)" dim (D.pos d) (tubeof normal) args

  and level : type a b m n. formatter -> level -> (a, m, n, b) Modalcell.t -> unit =
   fun ppf l key -> fprintf ppf "LVar (%d,%d,%s)" (fst l) (snd l) (Modalcell.to_string key)

  and neu_head : type mode fail. formatter -> (mode, fail) neu_head -> unit =
   fun ppf h ->
    match h with
    | Failed _ -> fprintf ppf "Failed"
    | Live h -> head ppf h

  and head : type mode s. formatter -> (mode, s) head -> unit =
   fun ppf h ->
    match h with
    | Var { level = l; key; _ } -> level ppf l key
    | Const { name; ins } ->
        let (To p) = deg_of_ins ins in
        fprintf ppf "Const (%s, %s)" (print_to_string (PConstant name)) (string_of_deg p)
    | Meta { meta; env = e; ins } ->
        let (To p) = deg_of_ins ins in
        fprintf ppf "Meta (%s, %a, %s)" (Meta.name meta) env e (string_of_deg p)
    | UU (_, n) -> fprintf ppf "UU %a" dim n
    | Pi { x; doms; cods; _ } ->
        let (BindFam b) = BindCube.find_top cods in
        fprintf ppf "Pi^%s (%s, %a, (... %a))"
          (string_of_dim (CubeOf.dim doms))
          (match top_variable x with
          | `Named x -> x
          | `Anon _ -> "_")
          (cubeof value) doms binder b
    | Stuck _ -> fprintf ppf "Stuck (?)"

  and binder : type mode modality dom b s. formatter -> (mode, modality, dom, b, s) binder -> unit =
   fun ppf (Bind { env = e; modality; filter = _; ins = i; body }) ->
    fprintf ppf "Bind (%a, %s, %s, %a)" env e (Modality.to_string modality) (string_of_ins i) term
      body

  and inst_canonical : type mode m k mk e n.
      formatter -> (mode, m, k, mk, e, n) inst_canonical -> unit =
   fun ppf { mode = _; canonical; tyargs; ins; fields = _; inst_fields = _ } ->
    fprintf ppf "(%s, %a, (evdim=%s)%s, ?)"
      (match canonical with
      | UU _ -> "UU ?"
      | Pi _ -> "Pi ?"
      | Data _ -> "Data ?"
      | Codata _ -> "Codata ?")
      (tubeof normal) tyargs
      (string_of_dim (cod_left_ins ins))
      (string_of_ins ins)

  and denv : type mode b n. int -> formatter -> (mode, n, b) Value.env -> unit =
   fun depth ppf e ->
    match e with
    | Emp (_, d) -> fprintf ppf "Emp %a" dim d
    | Ext { env = e; filter; values = `Ok v; _ } ->
        fprintf ppf "%a <%s %a" env e
          (Modality.to_string (Modality.filter_modality filter))
          (cubeof (dvalue depth))
          v
    | Ext { env = e; values = `Lazy v; _ } ->
        fprintf ppf "%a <; %a" env e (cubeof (lazy_eval depth)) v
    | Act (e, o) ->
        let opstr =
          match op_of_opt o with
          | Some (Op (f, d)) -> string_of_sface f ^ "," ^ string_of_deg d
          | None -> "None" in
        fprintf ppf "%a <* (%s)" env e opstr
    | Lock (e, g) -> fprintf ppf "%a <%%lock %s" env e (Modality.to_string (Modality.of_gen g))
    | Prekey (e, key) -> fprintf ppf "%a <%%pre %s" env e (Modalcell.to_string key)
    | Permute (_, e) -> fprintf ppf "(%a) permuted(?)" env e
    | Shift (e, mn, _) -> fprintf ppf "%a << %a" env e dim (D.plus_right mn)
    | Unshift (e, mn, _) -> fprintf ppf "%a >> %a" env e dim (D.plus_right mn)
    | Ctx ctx -> ordered_ctx ppf ctx

  and env : type mode b n. formatter -> (mode, n, b) Value.env -> unit = fun ppf e -> denv 0 ppf e

  and term : type mode b s. formatter -> (mode, b, s) term -> unit =
   fun ppf tm ->
    match tm with
    | Var (Index (x, fa, _, _)) ->
        fprintf ppf "IVar %d.%s" (Tctx.int_of_insert x) (string_of_sface fa)
    | Const c -> fprintf ppf "Const %s" (print_to_string (PConstant c))
    | Meta (v, _) -> fprintf ppf "Meta %s" (print_to_string (PMeta v))
    | Field (_, Modal (_, _, tm), fld, ins) ->
        fprintf ppf "Field (%a, %s%s(%s))" term tm (Field.to_string fld) (string_of_ins ins)
          (string_of_dim (dom_ins ins))
    | UU (_, n) -> fprintf ppf "UU %a" dim n
    | Inst (_, tm, args) -> fprintf ppf "Inst (%a, %a)" term tm (tubeof term) args
    | Pi
        (type k n dom modality)
        ({ x; filter; doms = Modal (_modality, _, doms); cods; _ } :
          (k, n, dom, modality, mode, b) pi_args) ->
        fprintf ppf "Pi^(%a) (%s, %a, (... %a))" dim (CubeOf.dim doms)
          (match top_variable x with
          | `Named x -> x
          | `Anon _ -> "_")
          (cubeof term) doms term
          (let (Cod (filt, t)) = CodCube.find_top cods in
           let Eq = Modality.filter_uniq filter filt in
           (t : (mode, (b, (modality, k) Tctx.dim_entry) Tctx.suc, s) term))
    | App (_, fn, _, _, Modal (_modality, _al, arg)) ->
        fprintf ppf "App (%a, %a)" term fn (cubeof term) arg
    | Lam (x, _, filter, body) ->
        fprintf ppf "Lam^(%s) (?, %s, %a)"
          (string_of_dim (dim_variables x))
          (Modality.to_string (Modality.filter_modality filter))
          term body
    | Constr (c, _, _) -> fprintf ppf "Constr (%s, ?, ?)" (Constr.to_string c)
    | Act (_, tm, s, _) -> fprintf ppf "Act (%a, %s)" term tm (string_of_deg s)
    | Key { tm; cell; _ } -> fprintf ppf "Key (%a, %s)" term tm (Modalcell.to_string cell)
    | Let _ -> fprintf ppf "Let ?"
    | Letonly { tm; ty; _ } -> fprintf ppf "Letonly (?, ?, %a, %a)" term tm term ty
    | Stuck_meta (_, tm) -> fprintf ppf "Stuck_meta (?, %a)" term tm
    | Struct _ -> fprintf ppf "Struct ?"
    | Match _ -> fprintf ppf "Match ?"
    | Split _ -> fprintf ppf "Split ?"
    | Realize tm -> fprintf ppf "Realize (%a)" term tm
    | Canonical c -> fprintf ppf "Canonical (%a)" canonical c
    | Unshift (n, _, tm) -> fprintf ppf "Unshift (%s, %a)" (string_of_dim n) term tm
    | Unact (_, tm) -> fprintf ppf "Unact (?, %a)" term tm
    | Shift (n, _, tm) -> fprintf ppf "Shift (%s, %a)" (string_of_dim n) term tm
    | Failed _ -> fprintf ppf "Failed"
    | Overflow -> fprintf ppf "Overflow"

  and canonical : type mode b. formatter -> (mode, b) canonical -> unit =
   fun ppf c ->
    match c with
    | Data { indices; evaldim = _; constrs; recursive = _; hints = _; tyfam = _ } ->
        fprintf ppf "Data (%d, (%a))" (Fwn.to_int indices)
          (pp_print_list
             ~pp_sep:(fun ppf () -> pp_print_string ppf " | ")
             (fun ppf (c, _) -> fprintf ppf "%s ?" (Constr.to_string c)))
          (Bwd.to_list constrs)
    | Codata { eta; fields; _ } ->
        fprintf ppf "Codata (%s, (%s))"
          (match eta with
          | Eta -> "Eta"
          | Noeta -> "Noeta")
          (String.concat ","
             (Bwd_extra.to_list_map
                (fun (CodatafieldAbwd.Entry (f, _)) -> Field.to_string f)
                fields))

  and entry : type dom modality mode x n b bb.
      formatter -> (dom, modality, mode, x, n, b, bb) Ctx.entry -> unit =
   fun ppf -> function
    | { bindings; modality; vis = Vis { dim; plusdim; hasfields = No_fields; names; _ }; _ } -> (
        match (D.compare_zero dim, D.compare_zero (D.plus_right plusdim)) with
        | Zero, Zero ->
            let x =
              match NICubeOf.find_top names with
              | `Named x -> x
              | `Anon _ -> "_" in
            let b = CubeOf.find_top bindings in
            fprintf ppf "(%s%a : %a)" x
              (pp_print_option (fun ppf l ->
                   fprintf ppf "(%a)" (fun ppf lvl -> level ppf lvl (Modalcell.id modality)) l))
              (Ctx.Binding.level b) value
              (Lazy.force (Ctx.Binding.value b).ty)
        | _ -> fprintf ppf "(?)")
    | _ -> fprintf ppf "(?)"

  and ordered_ctx : type mode a b. formatter -> (mode, a, b) Ctx.Ordered.t -> unit =
   fun ppf -> function
    | Emp _ -> ()
    | Snoc (c, ({ vars = Alias; _ } as e), _) -> fprintf ppf "%a alias%a" ordered_ctx c entry e
    | Snoc (c, ({ vars = Vars; _ } as e), _) -> fprintf ppf "%a %a" ordered_ctx c entry e
    | Lock (c, _) -> fprintf ppf "%a Lock" ordered_ctx c
    | Weaken (c, _) -> fprintf ppf "%a Weaken" ordered_ctx c

  let rec check : type a. formatter -> a check -> unit =
   fun ppf c ->
    match c with
    | Synth s -> synth ppf s
    | Lam { name; cube = _; implicit; dom; body } ->
        fprintf ppf "Lam(%s%s%a%s, %a)"
          (if implicit = `Implicit then "{" else "")
          (Option.value ~default:"_" name.value)
          (fun ppf ->
            Option.iter (fun ((_, x) : _ * a check located option) ->
                Option.iter (fun (x : a check located) -> fprintf ppf " : %a" check x.value) x))
          dom
          (if implicit = `Implicit then "}" else "")
          check body.value
    | Struct (_, flds) ->
        fprintf ppf "Struct(";
        Mbwd.miter
          (fun [ ((f : _ Asai.Range.located), _, (x : a check option Asai.Range.located)) ] ->
            let f =
              Option.fold ~some:(fun (f, ps) -> String.concat "." (f :: ps)) ~none:"_" f.value in
            match x.value with
            | Some x -> fprintf ppf "%s ≔ %a, " f check x
            | None -> fprintf ppf "%s ≔ ., " f)
          [ flds ];
        fprintf ppf ")"
    | Constr (c, args) ->
        fprintf ppf "Constr(%s,(%a))" (Constr.label_to_string c.value)
          (fun ppf ->
            List.iter (fun ((x : a check Asai.Range.located), (i : _ Asai.Range.located)) ->
                match i.value with
                | `Implicit -> fprintf ppf "{%a}, " check x.value
                | `Explicit -> fprintf ppf "%a, " check x.value))
          args
    | Numeral x -> fprintf ppf "Numeral(%s)" (Q.to_string x)
    | Empty_co_match -> fprintf ppf "Emptycomatch(?)"
    | Data _ -> fprintf ppf "Data(?)"
    | Codata _ -> fprintf ppf "Codata(?)"
    | Record (_, _, _, _) -> fprintf ppf "Record(?)"
    | SelfRecord _ -> fprintf ppf "SelfRecord(?)"
    | Refute (_, _) -> fprintf ppf "Refute(?)"
    | Hole _ -> fprintf ppf "Hole"
    | Realize x -> fprintf ppf "Realize %a" check x
    | ImplicitApp (fn, _, args) ->
        fprintf ppf "ImplicitApp (%a," synth fn.value;
        List.iter
          (fun (_, (x : a check Asai.Range.located)) -> fprintf ppf "%a, " check x.value)
          args;
        fprintf ppf ")"
    | Embed _ -> .
    | First tms ->
        fprintf ppf "First(%a)"
          (pp_print_list ~pp_sep:(fun ppf () -> pp_print_string ppf ", ") check)
          (List.map (fun (_, x, _) -> x) tms)
    | Oracle tm -> fprintf ppf "Oracle(%a)" check tm.value
    | Weaken (tm, Eq) -> check ppf tm

  and synth : type a. formatter -> a synth -> unit =
   fun ppf s ->
    match s with
    | Var (x, _) -> fprintf ppf "Var(%d)" (N.int_of_index x)
    | Const c -> fprintf ppf "Const(%a)" pp_printed (print (PConstant c))
    | Field (tm, fld, _) ->
        fprintf ppf "Field(%a, %s)" synth tm.value
          (match fld with
          | `Name (f, p) ->
              if List.exists (fun i -> i > 9) p then
                "." ^ f ^ ".." ^ String.concat "." (List.map string_of_int p)
              else "." ^ f ^ "." ^ String.concat "" (List.map string_of_int p)
          | `Int i -> "." ^ string_of_int i)
    | Key (tm, parts) -> fprintf ppf "Key(%a, #%s)" synth tm.value (String.concat "." parts.value)
    | Pi (_, _, _, _) -> fprintf ppf "Pi(?)"
    | HigherPi (_, _, _, _) -> fprintf ppf "HigherPi(?)"
    | InstHigherPi (_, _, _, _) -> fprintf ppf "InstHigherPi(?)"
    | App (fn, { value = Some arg; _ }, _) -> fprintf ppf "App(%a, %a)" check fn.value check arg
    | App (fn, { value = None; _ }, _) -> fprintf ppf "App(%a, .)" check fn.value
    | Asc (tm, ty) -> fprintf ppf "Asc(%a, %a)" check tm.value check ty.value
    | AscLam (x, _, dom, body) ->
        fprintf ppf "AscLam(%s, %a, %a)"
          (Option.value ~default:"_" x.value)
          check dom.value synth body.value
    | Let _ -> fprintf ppf "Let(?)"
    | Letrec (_, _, _) -> fprintf ppf "LetRec(?)"
    | Letonly (_, _, _) -> fprintf ppf "LetOnly(?)"
    | Act (_, _, _) -> fprintf ppf "Act(?)"
    | Match { tm; window = _; sort = _; branches = br; refutables = _; highers = _ } ->
        fprintf ppf "Match (%a, (%a))" synth tm.value branches br
    | Split { tm; _ } -> fprintf ppf "Split (%a, ?)" synth tm.value
    | UU mode -> fprintf ppf "%s" (Mode.name mode)
    | Fail _ -> fprintf ppf "Error"
    | ImplicitSApp (fn, _, arg) -> fprintf ppf "ImplicitSApp(%a, %a)" synth fn.value synth arg.value
    | SFirst (tms, arg) ->
        fprintf ppf "SFirst(%a, %a)"
          (pp_print_list ~pp_sep:(fun ppf () -> pp_print_string ppf ", ") synth)
          (List.map (fun (_, x, _) -> x) tms)
          (pp_print_option synth) arg
    | Calc _ -> fprintf ppf "Calc(?)"

  and branches : type a. formatter -> (Constr.label, a branch) Abwd.t -> unit =
   fun ppf brs ->
    match brs with
    | Emp -> ()
    | Snoc (Emp, br) -> branch ppf br
    | Snoc (brs, br) ->
        branches ppf brs;
        if not (Bwd.is_empty brs) then fprintf ppf ", ";
        branch ppf br

  and branch : type a. formatter -> Constr.label * a branch -> unit =
   fun ppf (c, Branch (vars, cube, body)) ->
    let strvar : string option -> string = function
      | Some x -> x
      | None -> "_" in
    let rec strnames : type a b ab. (a, b, ab) Namevec.t -> string = function
      | [] -> ""
      | [ x ] -> strvar x.value
      | x :: xs -> "{" ^ strvar x.value ^ "} " ^ strnames xs in
    let rec strvars : type a b ab. (a, b, ab) Patternvars.t -> string = function
      | [] -> ""
      | [ Cube x ] -> strvar x
      | Cube x :: xs -> strvar x ^ " " ^ strvars xs
      (* The last of the boundary names is the top face, which is displayed without braces. *)
      | [ Boundary ns ] -> strnames ns
      | Boundary ns :: xs -> strnames ns ^ " " ^ strvars xs in
    let mapsto =
      match cube with
      | `Normal _ -> "↦"
      | `Cube _ -> "⤇" in
    fprintf ppf "%s %s %s %a" (Constr.label_to_string c) (strvars vars.value) mapsto check
      body.value

  let ctx : type mode a b. formatter -> (mode, a, b) Ctx.t -> unit =
   fun ppf (Permute { ctx; _ }) -> fprintf ppf "Ctx (?, ?, %a)" ordered_ctx ctx
end

let dim d = PPrint.utf8string (Format.asprintf "%a" F.dim d)
let dvalue depth v = PPrint.utf8string (Format.asprintf "%a" (F.dvalue depth) v)
let value v = PPrint.utf8string (Format.asprintf "%a" F.value v)
let evaluation depth v = PPrint.utf8string (Format.asprintf "%a" (F.evaluation depth) v)
let head v = PPrint.utf8string (Format.asprintf "%a" F.head v)
let binder v = PPrint.utf8string (Format.asprintf "%a" F.binder v)
let env v = PPrint.utf8string (Format.asprintf "%a" F.env v)
let denv depth v = PPrint.utf8string (Format.asprintf "%a" (F.denv depth) v)
let term v = PPrint.utf8string (Format.asprintf "%a" F.term v)
let check v = PPrint.utf8string (Format.asprintf "%a" F.check v)
let synth v = PPrint.utf8string (Format.asprintf "%a" F.synth v)
let apps v = PPrint.utf8string (Format.asprintf "%a" F.apps v)
let entry v = PPrint.utf8string (Format.asprintf "%a" F.entry v)
let ordered_ctx v = PPrint.utf8string (Format.asprintf "%a" F.ordered_ctx v)
let ctx v = PPrint.utf8string (Format.asprintf "%a" F.ctx v)
