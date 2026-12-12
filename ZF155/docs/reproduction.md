# Reproduction

From the repository root, run `bash ZF155/scripts/check.sh`. The Python
check verifies the table digest, replays startup and follows both branches
of each decrement. It compares the resulting table, packed program image,
checkpoints, literal runner and Challenge with the checked-in Lean files.
It also checks that Comparator selects both Challenge theorems and that
the axiom audit covers them.
Run `python3 ZF155/scripts/generate.py --write` to regenerate those five
files. Edit the [generator](../scripts/generate.py) or the source definitions
it reads when the statement changes. Lean checks each packed instruction
and both successor slots in [Program](../formalization/ZF155/Machine/Program.lean)
before checking the decoder against the table.

Run `bash ZF155/scripts/check.sh --full` with Lean 4.36.0 to build the proof
and check the axiom report against [axioms.txt](axioms.txt). To copy the
proof, run `bash ZF155/scripts/export.sh /tmp/zf155-export` with a new
destination, then run the same checks from the exported root.

## What Comparator checks

Comparator runs separately from `--full`. Its [configuration](../formalization/comparator.json)
selects two declarations in [Solution](../formalization/Solution.lean).
The standalone [Challenge](../formalization/Challenge.lean) imports only
Std and includes the membership calculus, ZF axioms and history definitions
from Turing.

- `ZF155.blank_tape_nonhalting` rules out a halt at every standard time.
- `ZF155.independent` exhibits a closed sentence that represents the
  literal table's halting history at every assignment in every membership
  structure of the stated universe. ZF proves neither it nor its negation.

Solution supplies [`H155`](../formalization/ZF155/Independence/Sentence.lean) as the
witness. `run_agrees` relates each literal run to the simulated machine,
and `table_agrees` identifies the partial table used by the sentence.
The two Challenge placeholders are separate from Solution. The
[audit](../formalization/Audit.lean) also checks closedness, the history
equivalence, both unprovability theorems, the internal compiler and the
simulation. The only permitted Lean axioms are
`propext`, `Classical.choice` and `Quot.sound`.

## Verification record

Lean 4.36.0 built the proof and all 53 axiom reports matched
`axioms.txt`. The source checks verified 310 table cells and 2,313
decoder addresses in the checkout and in a fresh standalone export.
Comparator matched both declarations in the following Linux exports.

| Export | SHA-256 |
| --- | --- |
| Challenge | `951807255881e9d89a9bbc1ed394330cdfb3db1aa896151c5d56a81c64745f51` |
| Solution | `5cc48440b1e8785ab7f5c0c26fa331a553bf4cdaebe3cd620ad72b3b48396551` |
