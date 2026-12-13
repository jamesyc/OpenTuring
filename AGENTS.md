# Maintaining the proof packages

Start with the machine’s README, paper, theorem statements, and reproduction instructions.

## Optimization targets
- Code size. Do not give me 1 million lines of Lean code of certificates. 
  - Optimize for smaller code, think abstractly instead of concrete certificate runs, etc
- Code quality. Use good software engineering principles, DRY, etc
  - Usually this priority aligns with the "smaller code size" priority but not always
  - This takes priority if adding modularity adds a few lines, etc.
- Compile time/CPU use
  - Smarter/faster algos are better
- RAM use. Keep under 1.5GB ideally, under 4GB mandatory
  - Do not reduce parallelization to stay below 1.5GB, only do "free" RAM optimizations for 1.5GGB
  - Compile time priority needs to be balanced with RAM priority
    - That means 1% slower compiles to take RAM from 3GB to 1.5GB is fine
    - Reducing parallelism to go from 3GB to 1.5GB of RAM with double the compile time is not fine
    - Be smart about what type of optimizations to do. Prefer real optimizations over fake ones that double compile time.

## Package layout for new machines

- Keep one top-level folder per machine. The root README indexes the machines and links to reproduction
  instructions. Keep the repository license, ignore rules, and check dispatcher at the root.
- For new or migrated machines, use `data/` for the literal table and reference data, `paper/` for TeX and
  PDF, `docs/` for reproduction and provenance, and `scripts/` for checks, generators, and replay tools.
  Each machine’s `scripts/check.sh` runs source checks in Python-only CI. Its `--full` mode builds and
  audits the proof.
- Use `formalization/` as the machine’s Lake project, with the toolchain, Lake files, manifest, and
  machine-specific Lean modules there. Pin Lean 4.36.0 and a compatible mathlib revision. For a port, first
  build and audit the existing layout on the target toolchain.
- Migrate only the selected machines. Prioritize the smallest ZF, I3, and I0 machines, plus ZF192. Preserve
  other machines’ required support libraries and declaration namespaces.

## Shared library and dependencies

- The repository root is the `OpenTuring` Lake package. Migrated machines require `../..` from `formalization/`
  and import `OpenTuring.*`. Consult the [OpenTuring library guide](OpenTuring/README.md) before writing a proof and
  update it when public imports, obligations, or workflows change.
- Prefer existing mathlib, Foundation, and OpenTuring results. Organize project-owned proofs by mathematical
  object or operation under `OpenTuring.*`. One machine is enough to justify an extraction when a related
  machine could reuse the proof with different data or semantics.
- Keep machine and Palomar names out of the library, including imports and comments. Machines own their
  literal inputs, decoder certificates and leaf bounds, startup replays, compatibility with historical
  statements, and final theorem assembly.
- For set-model proofs, state the membership operations, admitted schema language, and choice principle
  the proof uses. Keep pure schemas available when a model carries an order or embedding. Update the
  [object-theory and Lean axiom reports](OpenTuring/Assumptions.md) and their audit when assumptions change.
- Import Foundation under its own name and publish local declarations under OpenTuring. Check public
  declarations and aliases with `lake env lean --run .github/audit/NamespaceOwnership.lean`. Compile
  public consumer examples with their actual imports. Put Lean examples under `.github/tests/<area>/`.
  CI runs each file in a separate Lean process. Register isolated package builds in
  `.github/ci/check_consumers.py`.
- Keep the pinned Foundation sources, validation records, and license in `Vendor/`. When changing
  the pin, update the provenance, source hashes, and patch notes. Preserve upstream notices on
  adapted code and record the revision and license in `OpenTuring/NOTICE.md`.
- Reuse the native terminal machine, register simulation, CGB2, and O’Rear APIs. Keep published
  namespaces and frozen statement definitions in the machine package. Check both the standard
  and model-internal proof translations when changing a code convention.

## Portability and verification

- Keep one maintained source copy. Pin externally fetched dependencies to immutable revisions. For
  unpublished work, document the standalone export via the machine’s `scripts/export.sh` and the common
  `OpenTuring/export.sh`. Include root Lake files, library sources, dependencies selected by the manifest, and
  their notices. Build it in a fresh directory with the original checkout and removed providers off the
  import path.
- Start every Lean file with a module header, including scripts, benchmarks and import fixtures.
  The pinned Palomar source check scans the whole checkout.
- Keep `Challenge.lean`, `Solution.lean`, `Audit.lean`, `comparator.json`, and `formalization.yaml` at
  the Lake project root. Preserve exact machine bytes, published declarations and types, and explicit
  assumptions. The Challenge uses Palomar-supported statement imports. The Solution proves the claims
  independently of Challenge placeholders. Audit every compared declaration against explicit permitted
  axioms.
- Add new machine folder names to the dropdown in `.github/workflows/palomar-preflight.yml`.
  Preflight finds the project at `<machine>/formalization` or the machine root in the selected commit.
  Keep paper, metadata, and README links synchronized.
- Publication CI cross-checks `comparator.json` projects against `scripts/check.sh` and the preflight
  dropdown. It uses Lake manifests and Lean imports to select dependent builds. Keep new build inputs
  covered by `.github/ci/publication.py`. The `publication` job requires every selected check to pass.
- Run `bash check.sh` for packaging changes. For proof, dependency, or import changes, build affected
  targets and consumers, audit axioms, and independently replay substantial changes. Record the actual
  toolchain, checked statements, and completed replay results for the verified source.
- Batch edits before long builds. Delegate long builds, axiom audits, and Comparator replays to a GPT-6.2
  Sol subagent to monitor through exit and investigate failures. When only verification remains, report its
  status and ask the user for the next task while the agent continues.

## Existing machine contracts

- **I0-387.** Compare and audit `I0_387.Standalone.exactClaim`, `i0Axiom`, and `haltingArithmetic`
  in that namespace. Replay the 15,152-step startup and both branches of each decrement in the
  compact source-to-physical map. Check changes to the decoder under the 4 GiB submission limit.
- **I3-276.** Build Challenge, Solution, and HaltGate. Keep `I3_276.exactClaim` and
  `I3_276.nonhalting_iff_consistency` in Comparator and the axiom audit. Check the literal table,
  106,890-step startup, and reference decoder graph.
- **ZF171.** Preserve all four compared theorems and intermediate audit declarations. Compare with
  `ZF171/docs/axioms.txt` and the independent Python decoder. Have the Lean printer enumerate the native
  program’s own labels and check its exit status before hashing its output.
- **PA196.** Keep the literal proof in the default build and both compared declarations in the audit.
  Preserve the separate Lake project and the namespaces of `ProofSources/PA196/Engine` and
  `ProofSources/PA196/ArithmeticSupport`.
- **ZF209 and ZF207.** Preserve their standalone Challenges, exact tables, explicit assumptions, per-process
  memory caps, final axiom audits, and independent replays. For ZF207, regenerate `paper/machine-table.tex`
  with `scripts/machine_table.py` and keep `scripts/compare_zf209.py` passing.
- **I3-380.** Preserve its standalone Challenge, literal table, decoder reference, and consistency and
  arithmetic soundness assumptions. Keep the paper appendix synchronized with `data/zfc-i3-native-380.tm`.
  Run `bash scripts/check.sh --full` from the machine folder and compare `PalomarI3380.exactClaim`.
- **ZF192.** Preserve the standalone project, exact table, blank-run replay, checked register invariants,
  and both compared statements. Audit the calibration and simulation declarations as well.

Use the designated inputs, keep papers self-contained, and verify attribution. Keep publication artifacts
scoped to the authorized machines and exclude caches, experiments, and private material. Leave changes
uncommitted. Commit, push, release, or change visibility only on the user’s instruction.
