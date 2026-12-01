## Project Overview

Narya is a proof assistant for higher-dimensional type theory, written in OCaml. It implements normalization-by-evaluation and typechecking for an observational-style theory with Id/Bridge types, parametricity, user-definable mixfix notations, record types, inductive/coinductive datatypes, and ProofGeneral interaction mode.

## Build and Test Commands

Requires OCaml 5.2.1+ and Dune 3.11+. Use `nix develop` for the development environment.

```bash
dune build              # Build the project
dune test               # Run all tests
dune test test/black/dtt.t   # Run a single cram test directory
dune promote            # Accept changed test output as new expected output
```

Format OCaml code with `ocamlformat` using the `.ocamlformat` config.

## Architecture

### Library layers (in dependency order)

- **`lib/util/`** — Generic data structures: backward lists, vectors, type-level arithmetic (Peano naturals via GADTs), monads, option/list utilities.
- **`lib/dim/`** — Dimension theory: cubical operators, faces, degeneracies. Defines the abstract dimension framework underlying higher-dimensional types.
- **`lib/core/`** — The largest module. Type checking, normalization-by-evaluation, syntax terms, evaluation, case trees, record/datatype definitions, global state, and the readback algorithm.
- **`lib/fparse/`** — Small parsing-combinator library (character and token layers, on-demand token stream), replacing fmlib-parse with the same observable behaviour; `README.md` records the semantics.
- **`lib/parser/`** — Lexer, parser (using `fparse`), user-definable mixfix notation system, scope management (via `yuujinchou`), and the elaboration from parsed syntax to core terms.
- **`lib/hott/`** — Bootstraps higher observational type theory definitions (Id types, refl, sym, etc.) that are built into the system.
- **`lib/top/`** — Top-level REPL and file execution interface, ProofGeneral interaction mode.

### Other directories

- **`bin/`** — Main executable entry point.
- **`js/`** — WebAssembly/JavaScript version via `js_of_ocaml`.
- **`test/black/`** — Cram-style integration tests (50+ test directories). Each contains `.ny` source files and a `run.t` file with expected CLI output.
- **`test/white/`** — Internal/unit tests.
- **`test/parser/`** — Parser-specific tests.
- **`test/proofgeneral/`** — ERT tests of the ProofGeneral mode, run in batch Emacs (some start a real narya); disabled without Emacs, skipped without ProofGeneral or with `NARYA_SKIP_PG_TESTS` set. `nix develop .#proofgeneral` provides both.
- **`docs/`** — Sphinx documentation (RST format), hosted on ReadTheDocs.
- **`proofgeneral/`** — Emacs ProofGeneral mode (`narya.el`).

## Key Coding Conventions

- Heavy use of **GADTs and phantom types** for encoding mathematical/type-theoretic invariants at the OCaml type level (e.g., type-level Peano naturals for arities, dimension tracking).
- **Backward lists** (`bwd` library) are used pervasively to maintain textual/left-to-right order while building structures by appending.  Should almost always be used instead of `List.rev`.
- **Algebraic effects** (`algaeff`) for threading state and error handling through the checker/evaluator.
- Single generic traversal functions specialized to maps, folds, and iterators.

## Type-Level Correctness

The codebase relies on GADTs and phantom types for compile-time guarantees. Don't trade them for runtime checks.

- **GADT ambiguity fixes.** When fixing GADT existential ambiguity/scope-escape errors, prefer **type annotations** over introducing helper functions that resolve the ambiguity at runtime (e.g., with a `Modality.compare` that could raise an exception on `Neq`). Type annotations maintain compile-time correctness guarantees without introducing code paths that could theoretically fail at runtime.
- **Never use `Obj.magic`**, even when a conversion looks logically sound but OCaml won't accept it. If a problem seems to need it, stop and ask.
- **Recurse on type-level structure.** When a function produces a length- or scope-indexed result (`Vec.t`, something counted by `Fwn`, a `Tbwd`-indexed term, a dimension), recurse directly on the type-level index so the result is correct by construction. Don't convert to `int`/`list`, recurse, and then re-check the length at runtime (`Fwn.compare (Vec.length …) n` + `Anomaly`). Prefer existing index-recursive helpers (`Vec.take_bwd`, `Vec.append` with a `Fwn.plus`, `Tbwd` combinators, `CubeOf`/`TubeOf` builders). If a local helper recursion is needed anyway, have it return the indexed result directly, e.g. in `take_bwd`'s `(leftover, vec)` shape, rather than building an intermediate list and converting.
- **`lib/dim` is to be generalized to multiple generators.** The long-term plan is to move from `Word(Unit)` (a single generator, isomorphic to the naturals) to free monoids over several generators (multi-direction parametricity). Functions that rely on commutativity (e.g. the old `D.plus_suc`/`D.suc_plus`) only hold in the single-generator case. When removing or replacing such code, restructure the algorithm genuinely, typically by consuming `word.ml`'s structured results (`Plus_suc`, `Suc_plus`, … GADTs with existentials and insertions) or by tracking generators explicitly in the data types. **Don't** paper over the dependence with a `Singleton` witness/module type, or with a runtime bridge using `G.compare`/`Word.compare` and `assert false` on `Neq`. Both amount to a singleton assumption.
- **Traversing several cubes with a GADT element family.** Instantiating the variadic cube traversals (`miterM` etc.) at a concrete multi-element `Tlist` while opening GADT existentials in their rank-2 field can blow up OCaml type inference (once ~15s/14GB for one expression). Route through a fixed-arity wrapper (like `Cube.miter2`) so the existential-opening happens in the caller's callback, checked against a simple signature. `Cube`'s public signature is spelled out by hand in `lib/dim/dim.mli`, so new `Cube` members must be added there too.

## Design Principles

- **No chimeric values.** Every value must be complete and consistent in a *single* context. In particular the `tm` and `ty` of a `normal` must live in the same context. Values carry no context type parameter, so OCaml can't check this; it's the programmer's invariant. A chimera typechecks and usually works, but any consumer that treats it as a real value in one context is latently wrong. If a computation seems to need two presentations of one thing, don't fabricate a value pairing them (or make the same variables twice with `dom_vars`). Pass the pieces separately to a lower-level entry point that takes them apart (e.g. `tyof_lower_codatafield`).
- **Energy parameters exist to share code** between kinetic and potential forms (kinetic records and potential comatches, lambdas and case-tree lambdas). Don't propose splitting an energy-polymorphic path into separate kinetic/potential copies. If a shared path looks risky, check which cases each energy can actually reach and critique those.
- **Don't forget arity 0** (parametricity with no endpoints, e.g. `narya -arity 0 -parametric`). It is valid and recurringly overlooked:
  - An arity-0 m-cube (m ≥ 1) has no proper faces and no vertices, so don't recover data by grabbing a boundary face or vertex (`Dim.vertex n` returns `None`).
  - Arity 0 still has instantiation: the trivial/empty one, displayed as a single `.` argument (e.g. `List⁽ᵉ⁾ (Id X) .`, `Type⁽ᵉ⁾ .`). Build the empty boundary tube and instantiate at it rather than leaving a value uninstantiated.
  - Discrete datatypes like `N` mask degeneracy bugs (their degeneracies collapse to dimension 0). Test with a non-discrete datatype (e.g. `List X` for `axiom X : Type`).
- **Cube variables are just syntax.** For the user, a cube variable (`x ⤇`, with faces `x.0`, `x.1`, `x.2`, …) is only a convenience for a family of separate ordinary variables. A feature must not behave differently on a cube variable's face than on an ordinary variable of the same type. If an implementation limitation (e.g. a cube being one context entry) makes a feature work for one but not the other, resolve it by changing the feature's rule, not by special-casing cubes.
- **Boundaries: datatypes vs. records/codata.** Boundaries of a higher-dimensional *datatype* behave like *indices*: they're determined by the constructor, so they must be distinct free variables for a match to refine. Boundaries of a higher-dimensional *record/codatatype* behave like *parameters*: the type has the same projections and tuple/comatch behaviour whatever the boundary. So a tuple match/split on a free cube variable must not require its boundary to be free variables, and an explicit motive of a higher-dimensional split is a family over the instantiated type of the discriminee only (as in dimension zero), never over its boundary (also for `Gel`). The principle is "pattern variables are free", not "their boundaries are free". Don't import datatype index-style requirements into record/codata matching.
- **`about` shows elaboration.** `about` (even of stored definitions) displays the elaborated term, not the source: omitted branches appear as the empty matches refuting them, solved holes appear as their values. Don't store source syntax or mark elaborated parts to reproduce the input. Hiding elaborated information belongs to display conventions or options.

## User-Facing Output

- **Error message text lives in `lib/core/reporter.ml`.** Pass structured data (names, counts, modalities, …) as the error code's arguments and build all wording in reporter.ml's message function. Don't `Printf.sprintf` a message at the `fatal` call site. If an error has several versions, give the code a polymorphic-variant argument distinguishing them (like `Universe_expected : [ `Check | `Synth ] * ...`), each variant carrying its own data.
- **The reformatter must never drop comments** in commands it preserves. Comments live in `Whitespace.t` lists, so when adding syntax to a command or notation, keep the whitespace after *every* parsed token (don't write `let* _ = token X` or `let* x, _ = …` in parsers), thread it into the command record, and print it back with `pp_ws`. Add a reformat test with block and line comments in each new position, and check idempotence (reformat twice, diff).
- **Single-character modalities print unspaced.** When `Modality.one_char ()` is on, every printer of a composite modality must run the generators together and attach them to the colon and bar, `(x :♭♯| A)`, never `(x : ♭ ♯ | A)`. This covers display, the reformatter (`Modalities.pp_modality`), and notation patterns (`User.pp_slot`). New code printing modality names from source name lists must check `one_char`.

## Testing

Tests are **cram tests**: each test directory under `test/black/` has `.ny` files (Narya source) and a `run.t` file containing the command and expected output. After making changes that affect output, run `dune test` then `dune promote` to update expected output, and review the diffs carefully.

- **Removing a feature that will be replaced.** Leave the now-failing tests in place: don't delete them and don't `dune promote` their degraded output (e.g. new parse errors). They are a checklist for the replacement. Only delete or promote them if told the feature is gone permanently.
- **Run `narya` only on copies of tracked `.ny` files.** It reformats the source file in place and writes `.nyo` and `.ny.bak.N` files next to it. For benchmarks or experiments, copy inputs to a scratch directory (re-copy before each run), and check `git status` after any run inside the repository.
