Contributions to Narya are welcome!  If you have code you want to contribute, please fork the repository and create a pull request.  If you aren't sure whether some contribution would be accepted, you may want to open an issue first to discuss it.

Please format OCaml code using `ocamlformat` with the options in the supplied `.ocamlformat` file.

Every error and warning that Narya reports has a code, defined in `lib/core/reporter.ml`, and the codes beginning with `E` are documented in `docs/source/error-codes.rst`.  If you add a code, remove one, or change its message or the situations in which it is reported, please update its entry in the same pull request, including the example, whose output should be what the current version of Narya prints.  A new code should go in the block of codes for its subject.  Please don't renumber existing codes without a good reason, since users and tools (such as the ProofGeneral mode) may refer to them.

If you are investigating performance, see [PROFILING.md](PROFILING.md) for the workloads worth measuring, how to set up `perf` and a `Gc.Memprof` retention profiler, and what the numbers looked like as of July 2026.

Narya is licensed under the GPL v3.0.  When submitting a pull request, you retain the copyright to your code, but you consent to its distribution in perpetuity under this license or any other open-source license that may later be adopted by the maintainers.
