# OpenTuring - for Turing Machine Formalization

OpenTuring is a reusable Lean 4 library for proofs about Turing machines, for quickly formalizing such proofs in Lean. The Lean components in this library are designed to be reusable and generalized for many different types of proofs, which saves a lot of time compared to creating a Lean proof from scratch.

Starting with a binary transition table, you can check a run from a blank tape or write down the claim “this machine halts on a blank tape” as a sentence of first-order set theory. If you designed the machine to run a register program, you can import the library and use the library’s simulation lemmas to prove that it runs the program correctly.

**[OpenTuring library README](OpenTuring/README.md)** — find the modules to reuse for your proof and follow a worked two-state example.

Build the library from the repository root with `lake build OpenTuring`.

## Reproduce a machine proof

From a full source tree, `bash check.sh` runs the repository’s Python tests, library and provenance checks, and the registered machines’ source checks. To narrow the machine checks to one package:

```sh
bash check.sh ZF155
bash check.sh ZF155 --full
```

`--full` also runs the selected machine’s Lean build and proof audits. Without a machine name it does this for every registered machine. It does **not** run the separate consumer matrix or hosted Comparator. For [Palomar preflight](.github/workflows/palomar-preflight.yml), supply the machine folder name and full commit SHA. Each machine’s README gives its toolchain and standalone reproduction instructions.

## Find and run individual checks

Use the [test runner](.github/ci/check_suite.py) from the project root. Listing and explaining cases require neither Lean nor Git. Use the ID returned by `list`, not a CI job number.

```sh
python3 .github/ci/check_suite.py list --mode fixture
python3 .github/ci/check_suite.py explain clean:membership
python3 .github/ci/check_suite.py run source:ZF155 --report results.json
```

| Example ID | What runs |
| --- | --- |
| `source:ZF155` / `machine:ZF155` | The package’s own source checks / its `--full` script, without the repository-wide checks. |
| `fixture:Logic/Membership.lean` | The existing Lean example in its own process, against the current package. |
| `clean:membership` / `host:host-dependencies` | A fresh consumer of an exported library / a consumer that already declares providers. |
| `external:future-consumer` | Build the [external examples](.github/ci/external/README.md) together in a separate Lake package against a source export. |
| `git:run` | A Git-installation test at an explicit `--git-ref` (full commit SHA). |
| `benchmark:Replay.lean` / `measure:CompactHistory.lean:compact:10` | Elaborate a benchmark / run a specific measurement with arguments. |
| `tool:foundation` / `audit:ownership` | Check vendored source hashes / audit public Lean namespaces. |

Build the OpenTuring imports listed by `explain` before running local Lean fixtures or benchmarks. The runner builds the test-only axiom helper when needed; for direct Lean invocations run `lake build OTAxiomCheck` if the fixture imports it. For guarded fixtures, the runner also checks that Lean rejects a deliberately forbidden import. A clean consumer checks installation, even if it shares the fixture’s source. To measure a second build explicitly, run `python3 .github/ci/check_consumers.py --case membership --warm`.

For library source changes, [CI](.github/workflows/check.yml) runs all local fixtures, the affected consumers and machines, the host and pinned-Git checks, and FutureConsumer. The publication build matrix covers local OpenTuring clients, not standalone legacy proofs. Weekly, manual, and unknown-base runs exercise that full matrix. The quick source checks and standalone/Palomar flows are unchanged. The job summary warns about retired test IDs, including individual fixtures in the single FutureConsumer build. A rename counts as a removal and an addition. The runner lists `ci:` entries for reference only; manual measurements are separate from benchmark compilation.

## Portable checks

Use a new destination directory. For a library-only bundle:

```sh
bash OpenTuring/export.sh --library ../library-snapshot
cd ../library-snapshot
python3 .github/ci/check_suite.py list --json
python3 .github/ci/check_suite.py run tool:foundation
```

For a machine with an exporter, run its script, for example `bash ZF155/scripts/export.sh ../machine-snapshot` from the source tree. From that snapshot’s root, run `bash ZF155/scripts/check.sh` or `python3 .github/ci/check_suite.py run source:ZF155`. Exports retain the library, vendored sources, examples and local runner. They omit publication routing, Git-installation cases and other machines. Lean builds may still need to fetch pinned dependencies.

The repository uses the [MIT license](LICENSE). [Vendored libraries](Vendor/README.md) retain their own notices.
