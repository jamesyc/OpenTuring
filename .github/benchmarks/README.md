# Replay and formula measurements

These runs used Lean 4.36.0 on an Apple M1 Max with one Lean worker and
`-M1536`. Peak RSS includes imported libraries. The timings are local
measurements, separate from the Linux machine submission checks.

## Packed replay

The machine writes a one and moves right at every step. Both strategies checked
the same 4,096 steps in 256 chunks of 16 against the same final tape. Lean
verified each chunk by reduction. Only the order of run-composition theorem applications
changed. These measurements predate consolidation under `PartialRun.advance`;
they are retained as historical measurements, not timings of the current source.

| Median of three processes | Linear | Balanced |
| --- | ---: | ---: |
| Lean elaboration profiler | 3.42 ms | 3.31 ms |
| Tactic execution | 72.8 ms | 72.9 ms |
| Kernel type checking | 495 ms | 522 ms |
| Wall time | 1.40 s | 1.41 s |
| Peak RSS | 1,174,159,360 B | 1,173,635,072 B |
| Output `.olean` before module headers | 330,640 B | 300,856 B |

Linear remains the default. The balanced tree saved about 9% of the compiled
artifact in this run. The timing difference is too small to justify changing the
default. To compare on another machine, build the tactic, copy the fixture to a
temporary file **inside the repository**, and compile the same module path twice.
The module path is recorded in the artifact and can affect its size. In a module
build, the `.olean.private` slice contains the proof bodies.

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
separately. Use your platform's time utility for process RSS. The benchmark ran
the modes in linear, balanced, balanced, linear, linear, balanced order.

## Membership transition formulas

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

For 32 states, independent `decide +kernel` proofs of the two expanded counts
both used 232 milliseconds of kernel type checking. Peak RSS was 1,491,746,816
bytes for rows and 1,492,172,800 for grouped. This table exercises a dense
encoding. Grouping can add a redundant numeral test for a state with two
missing transitions. Existing published sentences still use the row encoding.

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
