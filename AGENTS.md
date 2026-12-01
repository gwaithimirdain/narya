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

## GADT Ambiguity Fixes

When fixing GADT existential ambiguity/scope-escape errors, prefer **type annotations** over introducing helper functions that resolve the ambiguity at runtime (e.g., with a `Modality.compare` that could raise an exception on `Neq`). Type annotations maintain compile-time correctness guarantees without introducing code paths that could theoretically fail at runtime.

## Testing

Tests are **cram tests**: each test directory under `test/black/` has `.ny` files (Narya source) and a `run.t` file containing the command and expected output. After making changes that affect output, run `dune test` then `dune promote` to update expected output, and review the diffs carefully.
