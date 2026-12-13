# Reproduction

From the repository root, run `bash ZF159/scripts/check.sh`. Python checks
the table, reference graph, formula word, and generated Lean files. An
independent integer-coordinate simulation checks the entire tape at
11,960, 31,584 and 42,726 moves and rejects an altered initial write.
Regenerate source artifacts with `python3 -B ZF159/scripts/generate.py --write`.

With Lean 4.36.0 on the path, run `bash ZF159/scripts/check.sh --full`
to build and compare the [axiom report](axioms.txt). The build and audit
both use a 4 GiB limit per Lean process. The decoder's two source shards
build in parallel.

For an isolated package, run `bash ZF159/scripts/export.sh NEW_DIRECTORY`
and run both checks from the exported root. The exporter copies the local
OpenTuring package, vendored Foundation source, pinned Lake manifests, and notices.
The original checkout can be removed from the import path.

## What Comparator checks

The [Challenge](../formalization/Challenge.lean) imports only Std. The
[Solution](../formalization/Solution.lean) builds independently of it.

- `ZF159.startup_control` checks the root state and head coordinate after
  the 42,726-step startup. Lean also checks the whole tape and register frame.
- `ZF159.blank_tape_nonhalting` rules out a halt at every standard time.
- `ZF159.independent` gives one closed sentence that reads the literal
  table's halting history in all membership structures, and proves that
  ordinary ZF derives neither that sentence nor its negation.

The [numerical supplement](../formalization/ZF159/Supplement/NumericalBounds.lean)
is a separate default build target, audited as
`ZF159.numerical_bound_unprovable`. It uses the finite conjunction over
all tables of the stated size. Runs whose lengths are bounded by a
standard numeral are ordinary finite runs, even when interpreted in a
nonstandard model. The proof pads the literal with unreachable working
states to cover every larger standard size.

The [audit](../formalization/Audit.lean) covers the compared statements
and the proof's principal internal stages. The only permitted Lean axioms
are `propext`, `Classical.choice`, and `Quot.sound`.

The set-model comparison uses the pure membership language with equality,
the ordinary closed ZF rows, and pure parameterized Separation and
Replacement. The internal model argument needs neither global choice nor
an assumption that the model is transitive. See OpenTuring's
[assumption guide](../../OpenTuring/Assumptions.md) for the distinction between
the object-theory and Lean axioms.

## Verification record

Lean 4.36.0 built the 3,734-job project, and all 17 axiom reports matched
the checked-in report. The Python checks verified 318 table actions,
all three whole-tape checkpoints, and both returns at each of the 992
decrement sites.

The Linux exports for Comparator have the following hashes.

| Export | SHA-256 |
| --- | --- |
| Challenge | `5302d4b207f37a7981303f465d60f9c26b091937273589916c497777d3f65abf` |
| Solution | `941c39ee31b846d7a6218bf1516fd361ded19740c66946198856f64820a267e5` |
