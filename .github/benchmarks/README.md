# Replay and formula measurements

Use Lean 4.36.0 with one worker and `-M1536`. These are local measurements,
not machine submission checks. Peak RSS includes imports.

## Packed replay

[Replay.lean](Replay.lean) writes 4,096 ones in 256 chunks of 16. Only the
order of composition changes. Before `PartialRun.advance`, balanced saved
about 9% of artifact size without improving wall time on an M1 Max. Linear
is still the default. Compare on the same module path (part of the artifact)
in separate processes; proof bodies live in `.olean.private`.

```sh
lake build OpenTuring.Verification.PackedReplay
dir=$(mktemp -d .lake/replay.XXXXXX)
cp .github/benchmarks/Replay.lean "$dir/Sample.lean"
lake env lean -j1 -M1536 -o "$dir/Sample.olean" "$dir/Sample.lean"
wc -c "$dir/Sample.olean.private"
sed 's/^  replay_segment 16$/  replay_segment 16 balanced/' \
  .github/benchmarks/Replay.lean > "$dir/Sample.lean"
lake env lean -j1 -M1536 -o "$dir/Sample.olean" "$dir/Sample.lean"
wc -c "$dir/Sample.olean.private"
```

Lean's profiler reports elaboration, tactic execution, and kernel type checking
separately. For timings, alternate run order and compare medians.

## Membership transition formulas (unary rows)

The raw `binaryStep` and `groupedBinaryStep` builders here retain unary labels.
The sample has dense state numbers, two defined rows per state, and right-moving
self-loops. Grouping the two reads shares the source numeral. Expanded nodes
count constructors with multiplicity. Distinct nodes count structurally unique
subformulas after interning, independently of the runtime allocator. Wire bytes
are the length of a preorder encoding with one byte per constructor and unsigned
LEB128 variable indices.

| States | Encoding | Expanded nodes | Distinct nodes | Wire bytes |
| ---: | --- | ---: | ---: | ---: |
| 2 | Rows | 17,625 | 435 | 30,737 |
| 2 | Grouped | 17,601 | 433 | 30,697 |
| 32 | Rows | 308,865 | 943 | 541,697 |
| 32 | Grouped | 301,761 | 911 | 528,577 |
| 128 | Rows | 1,579,521 | 2,575 | 2,805,761 |
| 128 | Grouped | 1,465,089 | 2,447 | 2,593,537 |

These are dense tables. Grouping can add a redundant numeral test for
states missing both transitions. Published sentences still use row encoding.

```sh
lake build OpenTuring.Logic.FormulaSize OpenTuring.Logic.GroupedBinaryStep
lake env lean -j1 -M1536 --run .github/benchmarks/FormulaSize.lean rows 128
lake env lean -j1 -M1536 --run .github/benchmarks/FormulaSize.lean grouped 128
```

For the kernel check, append one of the following examples to a temporary copy
of the fixture, enable `profiler`, and run `lake env lean -j1 -M1536` on it.

```lean
example : (sample 32 false).nodes = 308865 := by decide +kernel
example : (sample 32 true).nodes = 301761 := by decide +kernel
```

## Complete membership histories with a sparse state code

[CompactHistory.lean](CompactHistory.lean) builds a closed blank-tape sentence
for a single state numbered `2^k - 1`. One row loops and one is missing. The
label occurs four times: initial state, source, destination and missing row.
The other 7,772 constructors are fixed. The benchmark checks the actual tree
against `7772 + 4 * C`, where `C` is `14 * (2^k - 1) + 4` in unary and
`18 + 25 * (k - 1)` for guarded doubling on this all-ones input.
At 24 bits the unary prediction is 939,531,828 nodes. **That tree was not
built.** The benchmark limits unary input to ten bits.

The expected counts below measure syntax, not evaluation in a model.

```sh
lake build OpenTuring.Logic.FormulaSize OpenTuring.Logic.BinaryHaltingFormula.Syntax
sample=.github/benchmarks/CompactHistory.lean
lake env lean -j1 -M1536 --run "$sample" unary 10
lake env lean -j1 -M1536 --run "$sample" compact 10
lake env lean -j1 -M1536 --run "$sample" compact 24
```

For the kernel check, append `set_option profiler true` and **one** example
to a temporary copy of the fixture. Compile with `lake env lean -j1 -M1536`
and measure peak RSS of the Lean process.

```lean
example : (sample true (2^10 - 1)).formula.nodes = 65076 := by decide +kernel
example : (sample false (2^10 - 1)).formula.nodes = 8744 := by decide +kernel
example : (sample false (2^24 - 1)).formula.nodes = 10144 := by decide +kernel
```
