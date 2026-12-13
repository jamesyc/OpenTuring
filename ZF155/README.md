# ZF155

The [155-state machine](data/zf155.tm) runs forever on a blank tape.
[Lean proves](formalization/ZF155.lean) that first-order ZF derives neither
its [closed halting sentence](formalization/ZF155/Independence/Sentence.lean) `H155` nor
its negation. The proof uses Lean’s cumulative hierarchy as a model of ZF. ZF155 is 
based on Glazer's ZF159, with the guarded hull G split into 3 formulae.

[Proof (PDF)](paper/zf155.pdf) · [TeX source](paper/zf155.tex)

## From the table to the sentence

[Solution](formalization/Solution.lean) connects the literal rows to both
the running machine and the [history described by the sentence](formalization/ZF155/Statement.lean).
[Simulation](formalization/ZF155/Machine/Simulation.lean) checks the 42,692-step startup
and uses the [decoder](formalization/ZF155/Machine/Decoder.lean) to relate the table
to an eight-register program with 2,313 sites. The native and arithmetic
proofs share the [emitter checks](formalization/ZF155/Execution/Emission.lean)
and [guard checks](formalization/ZF155/Execution/GuardChecks.lean).

## Why ZF cannot prove halting

The [trial invariant](formalization/ZF155/Search/Trial.lean) separates the counter
at the bottom of the stack from the [valid formulas](../OpenTuring/Calculus/GuardedHull/Semantics/Hull.lean)
above it. Each pass returns to instruction 20 after at least one step.
This [rules out a finite halt](formalization/ZF155/Search/Nonhalting.lean).
A ZF proof of `H155` would imply an actual halt by soundness in the
standard set model.

## Why ZF cannot prove nonhalting

The [reduction](formalization/ZF155/Independence/Reduction.lean) works inside each ZF
model, where proof codes and run lengths may be nonstandard.

1. The [guarded hull construction](../OpenTuring/Calculus/GuardedHull/Refutation.lean)
   turns an internal CGB2 refutation into a [word](formalization/ZF155/Search/Compiler.lean)
   producing code 1 under the machine’s [split rules](formalization/ZF155/Search/Rules.lean).
2. [Winning](formalization/ZF155/Search/Winning.lean) turns this into a word that
   forces a halt. [Scheduling](../OpenTuring/Search/Coverage/FixedConsumption.lean)
   accounts for leftover input, and [internal simulation](formalization/ZF155/Machine/Internal.lean)
   transfers the halt to the literal machine.
3. The [consistency transfer](../OpenTuring/Theory/ZF/Independence/CraigRefutation.lean)
   would turn a ZF proof of nonhalting into a proof by the calibrated
   arithmetic theory of its own consistency. Gödel’s second incompleteness
   theorem rules this out.

The audit also checks [coverage on natural numbers](formalization/ZF155/Supplement/Schedule.lean)
and [limits of direct translation](formalization/ZF155/Supplement/Obstruction.lean).
Neither is a premise of the independence theorem.

[Reproduce the checks](docs/reproduction.md) · [Table and conventions](docs/provenance.md)
