# ZF159

The [159-state binary machine](data/zf159.tm) never halts on a blank tape.
Lean proves that ordinary first-order ZF derives neither its
[closed halting sentence](formalization/ZF159/Independence/Sentence.lean)
nor its negation. The sentence denotes the exact table's halting history
in every membership structure of the stated universe. Lean also rules
out every [standard-numeral upper bound](formalization/ZF159/Supplement/NumericalBounds.lean)
provable in ZF at each standard size of at least 159 working states.

[Proof (PDF)](paper/zf159.pdf) · [TeX source](paper/zf159.tex) ·
[Reproduce the checks](docs/reproduction.md) · [Provenance](docs/provenance.md)

## Formalization Process

This proof was formalized with single GPT-6.2 Sol agent in approximately 25 minutes, using the OpenTuring library. (Total time elapsed was around 46 minutes, including time it takes Lean to compile and Comparator to run in a virtual machine)  
<img width="338" height="418" alt="file-f6e029bcd9cf74326311b780e9de774a" src="https://github.com/user-attachments/assets/151cc37e-0fac-419a-9714-907d11dda018" />

## Proof

[Glazer's December 11 notes](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md#zf159)
give the paper argument. The formalization follows the proof in the accompanying
[ZF159 draft](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/zf159-20261210/DRAFT.md).

1. The [simulation](formalization/ZF159/Machine/Simulation.lean) starts at
   the 42,726-step checkpoint and certifies 2,283 control windows. The
   [internal simulation](formalization/ZF159/Machine/Internal.lean) verifies
   the same register program in models of arithmetic.
2. The [proof stack invariant](formalization/ZF159/Search/Nonhalting.lean)
   protects the trial counter under the valid formulas. OpenTuring's guarded hull
   semantics supplies validity, including when the two witness-variable labels
   coincide.
3. The [proof compiler](formalization/ZF159/Search/Compiler.lean) works with
   internal proof codes. The [renewal proof](formalization/ZF159/Search/Schedule.lean)
   reaches a cursor that forces a halt. It handles the three-field and
   four-field exposure cases and bounds the residual before an incomplete
   triple.
4. The [consistency transfer](formalization/ZF159/Independence/Reduction.lean)
   takes the refutation and its resulting run in the same model. OpenTuring's
   calibrated comparison and Gödel's second incompleteness theorem rule
   out a ZF derivation of nonhalting. The standard cumulative set model
   supplies consistency and rules out a derivation of halting.

The [December 11 note](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md#zf159)
also states uniform EFA proof-transformation bounds and transfers to ZFC
and predicative NBG. The Lean independence theorem here concerns ordinary ZF.
