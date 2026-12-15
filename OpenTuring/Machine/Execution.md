# Machine execution contracts

| Use | Contract |
| --- | --- |
| `PartialRun.advance next start n` | Execute exactly `n` successful transitions. At zero the result is the starting state. An undefined transition returns `none` immediately, without traversing the remaining fuel. |
| `PartialRun.searchWithin next stop n start` | Test the starting state and every successful successor through step `n`. A match at step zero is allowed. |
| `PartialRun.searchAfterFirst next stop n start` | Search the same transition budget starting at step one. A zero budget always returns `none`. |

For an undefined-step convention, `advance_freeze` gives the exact offset:
`advance next start (n + 1) = next (freeze next n start)`. The frozen
clock retains the state **before** a missing transition. It does not
replace a terminal action that writes and moves. For that convention use
[terminal execution](Binary/Terminal/Execution.lean) and its
[active-endpoint bridge](Binary/Terminal/Simulation.lean).

`searchWithin_sound` returns an exact run of length at most the budget.
`searchAfterFirst_sound` also proves that the length is positive.
Binary machines, finite binary zippers, register programs, packed machines, offset tables, and finite offset windows use `PartialRun.advance` with their own `step` functions. `PartialRun.Halts` and `Machine.Simulation.SegmentSimulation` supply their shared halting and simulation contracts. `Machine.Correspondence` relates the packed and binary transition counts.
For an unbounded relation, `PartialRun.Moves` and `PartialRun.Positive`
correspond to exact runs by their `iff_advance` theorems. Symbolic tape execution
uses these same executors. `searchAfterFirst_trace` constructs an unframed trace;
`searchWithin_trace` lifts a bounded search under a caller-proved frame law.
`Trace.of_advance` also accepts any map preserving successful symbolic steps.
There are no independent symbolic replay or local-run implementations.

For simulations with silent source steps, [StutteringSimulation](StutteringSimulation.lean)
allows an empty target segment only when an explicit well-founded rank decreases.
The rank may depend on both states and may use any well-founded relation.
`halts_iff` reflects and preserves halting by combining rank descent with the
remaining target run length. [Example](../../.github/tests/Machine/StutteringSimulation.lean)

## Checked programs and source tables

`ProgramTree.check` returns a `Checked` certificate for all or selected sites.
`Checked.instruction_resolves` certifies a selected site under any physical
register map. `CheckedFrom` also records membership of the initial site and
closure under execution for its register map. `CheckedFrom.run_resolves`
carries resolution evidence to each reached site. For an intentionally partial
source, `ProgramTree.programWithFallback` requires the caller to supply the
fallback instruction. The library does not choose a halt policy for the caller.

`ProgramTree.branch` computes the cached leaf count from its children.
An `IndexedDAG` stores each shared node once and enforces acyclicity through
backward references. `lookup_eq_unfoldTree` identifies indexed lookup with
the same path and instruction in the unfolded tree. `countArray` computes the
counts in node order; `checkCounts` validates their local equations and
`prepare` returns the checked cache. `lookup`, `locate` and `instruction?` use
that cache directly, and their theorems identify the result with the unfolded
tree. `lookupUncached` remains the explicit uncached operation.

`compressJumps` inlines finite jump chains within a budget. Its positive
segment simulation proves halting equivalence. A closed jump-only region
keeps its original instructions and cannot halt. `Program.compact` restricts
a register program to a closed retained set and renumbers it through a
bijection, preserving exact runs under the change of labels.

`Machine.ofLiteral` accepts a raw packed numeral. `Table.Canonical` tests
whether unused high bits are zero for a specified row count. `Table.SourceIdentity`
also requires the imported row count and agreement at every ordered row.
For paired rows, `Machine.ofTransitions_sourceIdentity` gives that evidence
on success. If the input comes from a file, verify its bytes independently and
retain the relationship between those bytes and the ordered row list.

## Diagnostic and symbolic execution

`RowFormat.packRows` identifies the first overflowing row by index,
target, and capacity. `Window.runUntil` distinguishes a stop match,
right edge, missing left cell, exhausted fuel, and a halt. A right-edge result
projects to the boundary window through `WalkOutcome.forget`. The walker has one scalar loop; projection does not replay transitions.
`SelectorTree.run` distinguishes fuel exhaustion, an explicit rejection,
and empty dispatch. Callers can project an `Except` result with `toOption` without repeating the traversal.

`Worklist.inspect` distinguishes a closed exploration, rejected node and
exhausted budget, retaining the visited set and pending queue. `resume`
continues that state and preserves its processed-entry counter. Fuel counts
queue removals, including duplicates and missing-row probes. Previously visited
rows are not read again during resumption, so the decoder must agree there. `IndexedSuccessors` checks every successor
in the returned list, without a binary-branch restriction.

`PackedHeader.scan` distinguishes a matched state, an undefined next
step and exhausted fuel. An eight-cell skip is allowed only after
`clearPrefix` verifies all seven intermediate states against the supplied
stop predicate. Scan fuel counts inspected scan positions, so a safe skip
consumes one unit; it is not a native-transition count.

`Tape.symStepCost` reads the native transition count using the register valuation.
A bit step costs one. A block scan costs the block length times the cost per mark,
including zero for an empty block. `TraceCost` adds these counts and gives pose
changes zero cost. Use `TraceCost.realizes` for the exact native execution and
`FirstTrace.costed_positive` when the first operation has positive native cost.

`WordReading` shares the normalization and fixed-mark extraction laws
between natural and model tape interpretations. The arithmetic tape
backend accepts any packed row format. `Tape.Model.trace_model`
interprets a symbolic trace over an arithmetic model, and `replay_of_run` transfers an
exact native run to the arithmetic clock at its standard step count.
