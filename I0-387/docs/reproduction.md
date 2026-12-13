# Reproduction

From the repository root, run `bash check.sh I0-387`. Python reads the
published transition table and both Lean literals, checks the paper appendix,
replays the 15,152-step startup, and reconstructs the physical decoder and
the edited 511-character source word. It also checks that `offsetMachine` wraps
the published raw `machine` and that the published `blankHalts` definition uses
that raw table directly. The simulation and arithmetic proofs use the typed
offset representation; the frozen Challenge retains its published definitions.

The Lean project lives in `I0-387/formalization`. It uses Lean 4.36.0,
the pinned mathlib, Foundation, and the root OpenTuring package. From the
repository root, build the Challenge and Solution and run the axiom audit
and independent decoder cross-check with

```sh
bash I0-387/scripts/check.sh --full
```

The controller maps each reachable source label to a physical instruction.
Inherited labels use bit reversal. An edited macro follows a short branch
route from its operator entry. Several silent physical addresses can lead to
the same instruction. The kernel checks the instruction and its successor
edges at all 15,103 mapped labels. The decoder builds known tape windows
directly from the address bits. Its bounded tape walk uses the checked
`OpenTuring.Machine.Offset.Window.runUntil` implementation. To check the map
on its own, build `I0_387.Comparison.Verified`.

[Verified.lean](../formalization/I0_387/Comparison/Verified.lean) checks
at most eight rows per leaf and covers every row from 0 through 15,102.
On the capped Linux build, this module compiled in 669 seconds. The
baseline with the earlier tape walk and 32-row leaves took 1,330 seconds
on the same runner. Building the optimized decoder target with pinned
dependencies already available took 700.35 seconds wall time and 701.344
CPU seconds, including regeneration of the packed rows. The cgroup
peaked at 1,025,445,888 bytes. Sampled anonymous memory peaked at
461,148,160 bytes, and maximum process RSS was 896,756 KiB.

An independent Python decoder reproduced all 15,103 Lean address pairs and
checked all 22,164 outgoing edges, including both outcomes of each decrement.
The optimized and baseline Lean dumps were byte-for-byte identical, with
SHA-256 `b3ba40fa5ae74f4e2c1abb0041eb43614412782c1f7afcec8a8cff9b65bb76c9`.
To repeat just that cross-check from the formalization directory after building
`I0_387.Comparison.Rows`, run

```bash
set -o pipefail
lake env lean --run ../scripts/dump_mapping.lean | python3 ../scripts/verify_decoder.py --mapped-rows
```

The [Solution](../formalization/Solution.lean) combines two results from
OpenTuring. The forward transfer covers successor and limit heights and gives
consistency of the rank theory from consistency of ZFC + I₀. The reverse
transfer constructs a ZFC + I₀ model that preserves the rank model’s
arithmetic. These results let the machine proof transfer nonhalting and its
unprovability directly. The paper describes the earlier route through a PA
equivalence with I0-469.

The Lean audit of the Solution reported the following dependencies.

| Compared declaration in `I0_387.Standalone` | Axioms |
| --- | --- |
| `exactClaim` | `propext`, `Classical.choice`, `Quot.sound` |
| `haltingArithmetic` | `propext`, `Classical.choice`, `Quot.sound` |
| `i0Axiom` | `propext` |

The historical standalone Linux ARM64 build passed `--full` on Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) under a 1.5 GB cgroup
limit (1,499,996,160 bytes) with swap disabled. With the decoder and
unaffected dependencies already built, the pointed dependent-choice
refactor took 1,158.83 seconds wall time and 1,164.183 cgroup CPU seconds
to rebuild, audit and cross-check. The cgroup reclaimed cache at the limit
without an out-of-memory event. The final incremental run reused compiled
dependencies from staged builds and passed in 38.74 seconds wall time
and 35.064 cgroup CPU seconds. Its cgroup peaked at 610,705,408 bytes.
Maximum process RSS was 1,448,900 KiB and includes shared pages.

Run the submission comparison on Linux from `I0-387/formalization` with
`lake comparator --config comparator.json`. It compares `exactClaim` and the
two concrete definitions `i0Axiom` and `haltingArithmetic` in
`I0_387.Standalone`.

The historical record dated December 10, 2026 reports that stock NanoDa and
the default Lean kernel accepted the standalone exports under a 4 GiB cgroup limit with swap
disabled. Comparator used `--challenge-from-export Challenge.export`
and `--solution-from-export Solution.export` to replay the files from
the standalone build. It took 1,233.76 seconds wall time and 1,930.658
cgroup CPU seconds. The cgroup peaked at 2,397,937,664 bytes, including
cache, with no memory-limit or out-of-memory events. Sampled anonymous
memory peaked at 1,850,634,240 bytes. The sampled process RSS high-water
marks were 1,565,660 KiB for Nanoda and 984,116 KiB for the Lean checker.

In an earlier optimized trial under the 1.5 GB limit, the default Lean
kernel accepted the export, and the cgroup killed Nanoda for exceeding
the memory limit. The 1.5 GB cap applies to the verified decoder and
standalone build, while the full stock replay was verified at 4 GiB.
Regenerating those exports independently reproduced both SHA-256 hashes.

| Export | SHA-256 |
| --- | --- |
| `Challenge.export` | `dc57982a0d794cf01268a290031eebe16c9612023565a53ca0dfa7f4075c0658` |
| `Solution.export` | `7ddaea89043d0ff8ad33833bc29138661a02066eafe09dd4dee955886565957c` |

To export the current source and its local dependencies, run
`bash I0-387/scripts/export.sh /tmp/i0-387-export` from the repository root.
Use the same project-relative path inside the exported directory.
