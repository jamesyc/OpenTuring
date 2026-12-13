# B279

## What is proved

Write B for **ZF + there exists a Berkeley cardinal**, and H for the fixed
halting sentence generated from the literal machine.

```text
Actual blank-tape nonhalting  ↔  B is syntactically consistent.

Con(B)  →  actual nonhalting ∧ B does not prove ¬H.

Arithmetic Sigma-1 soundness of B  →  B proves neither H nor ¬H.
```

H represents internally finite histories of the exact machine, including in
models with nonstandard natural numbers. Consistency and soundness are
explicit hypotheses; neither is assumed as a Lean axiom or proved here.
[Statement](formalization/Berkeley_279/Statement.lean) ·
[Halting representation](formalization/Berkeley_279/Proof/HaltingFormula.lean) ·
[Arithmetic meaning](formalization/Berkeley_279/Proof/Arithmetic.lean)

## Fixed theory and machine

`Theory.Axiom` adds exactly `Theory.berkeleyAxiom` to the shared ZF predicate.
The Berkeley sentence describes an infinite initial ordinal delta, with
internally set-coded elementary self-embeddings of every transitive set
containing delta and critical points cofinal below delta. Elementarity uses
uniform internal satisfaction. This definition is separate from the compact
graph sentence; their equivalence is proved over ZF.
[Axiom](formalization/Berkeley_279/Theory/Axiom.lean) ·
[Graph equivalence](formalization/Berkeley_279/Theory/GraphEquivalence.lean)

The object-language Axiom of Choice is not added. Ambient Lean
`Classical.choice` is a distinct, explicitly permitted kernel axiom.
[Theory definition](../OpenTuring/Theory/Berkeley/ZF.lean) · [Lean axiom audit](formalization/Audit.lean)

The literal [table](data/berkeley-279.tm) has 279 working states and 558 actions.
Its compact-table SHA-256 is:

```text
f9e2d777fe666c461d6369bba1c3ef53b0ba14fcbe48980e24982f75314dc8f2
```

The exact 72,604-step startup, 877-operation emitter, four emitted ASTs, and
282-to-279 quotient are retained.
[Bindings](formalization/Berkeley_279/Machine/Bindings.lean) ·
[Startup](formalization/Berkeley_279/Machine/Startup.lean) ·
[Emitter](formalization/Berkeley_279/Source/Verified.lean) ·
[Quotient](formalization/Berkeley_279/Machine/Quotient.lean)

## Shared Berkeley theory

The canonical axiom and its semantic interpretation live under
[`OpenTuring.Theory.Berkeley`](../OpenTuring/Theory/Berkeley/Sentence.lean). The machine's
`Berkeley_279.Theory` modules fix its published axiom predicate and arithmetic
soundness hypothesis. Later machines can import the shared theory directly.
See the [OpenTuring library guide](../OpenTuring/README.md) for related interfaces.

## Proof structure

| Stage | Checked source |
| --- | --- |
| Exact physical halting iff a native refutation exists | [Search/Correctness](formalization/Berkeley_279/Search/Correctness.lean) |
| Native consistency iff ZF plus the graph sentence is consistent | [Interpretation/Completeness](formalization/Berkeley_279/Interpretation/Completeness.lean) |
| Graph sentence iff the separately defined Berkeley axiom | [Theory/GraphEquivalence](formalization/Berkeley_279/Theory/GraphEquivalence.lean) |
| Actual nonhalting iff consistency of the intended theory | [Proof/Consistency](formalization/Berkeley_279/Proof/Consistency.lean) |
| Concrete recursive arithmetic theory and omega-consequence admission | [ArithmeticTheory](formalization/Berkeley_279/Proof/ArithmeticTheory.lean), [ArithmeticAdmission](formalization/Berkeley_279/Proof/ArithmeticAdmission.lean) |
| Internal refutations force literal halting, including nonstandard lengths | [ArithmeticForcing](formalization/Berkeley_279/Proof/ArithmeticForcing.lean), [InternalSearch](formalization/Berkeley_279/Proof/InternalSearch.lean) |
| Second incompleteness and final conditional independence | [SecondIncompleteness](formalization/Berkeley_279/Proof/SecondIncompleteness.lean), [Independence](formalization/Berkeley_279/Proof/Independence.lean) |

Craig padding, structural formula translation, definable proof compilation,
and scheduler invariants are reusable. Finite decoder checks bind the literal
control table; general proofs handle arbitrary register values and internally
long derivations.

## Reproduce

From the repository root, run `bash check.sh B279` for the source checks or
`bash check.sh B279 --full` for the Lean build and axiom audit. The two
published declarations are `Berkeley_279.exactClaim` and
`Berkeley_279.nonhalting_iff_consistency`. See the
[build, standalone export and Comparator instructions](docs/reproduction.md)
and [source provenance](docs/provenance.md).
