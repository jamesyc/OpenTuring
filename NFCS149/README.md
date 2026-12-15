# NFCS149 on Lean 4.36.0

This package formalizes the literal 149-state machine with the shared
OpenTuring library. It proves exact calibration against NF+CS refutation and
consistency, negative unprovability under consistency, and two-sided
independence of one fixed halting sentence under the explicitly stated
arithmetic Σ₁-soundness assumption.
[Final theorem assembly](formalization/NFCS149/Independence.lean)

The final statements use the actual machine, its blank-start execution, and
the existing NF+CS proof calculus:

```lean
NFCS149.halting_iff_refutable :
  machine.Halts ↔ OpenTuring.Theory.NF.withCS.Derives .bot

NFCS149.nonhalting_iff_consistent :
  ¬machine.Halts ↔ OpenTuring.Theory.NF.withCS.Consistent

NFCS149.not_derives_nonhalting
    (consistent : OpenTuring.Theory.NF.withCS.Consistent) :
  ¬OpenTuring.Theory.NF.withCS.Derives
    (OpenTuring.Logic.Membership.Neg haltingSentence.formula)

NFCS149.two_sided_independence
    (sound : OpenTuring.Theory.NF.SigmaOneSound OpenTuring.Theory.NF.withCS) :
  ¬OpenTuring.Theory.NF.withCS.Derives haltingSentence.formula ∧
  ¬OpenTuring.Theory.NF.withCS.Derives
    (OpenTuring.Logic.Membership.Neg haltingSentence.formula)
```

`SigmaOneSound` means standard truth for arithmetic sentences certified by
the library's positive syntactic `IsSigmaOne` grammar whose fixed
finite-cardinal translation is derivable in the displayed set theory.
That grammar is a sufficient syntactic criterion, not a normalizer for
arbitrary equivalent presentations of Σ₁ sentences.
It is an explicit mathematical assumption. Consistency alone is the
assumption of the negative unprovability direction. The development does
not prove consistency or arithmetic soundness of NF+CS.
[Soundness definition](../OpenTuring/Theory/NF/ArithmeticSoundness.lean) ·
[Syntactic criterion](../OpenTuring/Arithmetic/Model/SigmaOne.lean) ·
[Fixed halting sentence](formalization/NFCS149/ArithmeticSentence.lean)

The formerly separate finite-bank obligation is supplied by
`OpenTuring.Theory.NFU.Foundation.FiniteBank.proves_bank`. The final machine
theorems take no finite-bank premise. The earlier
`IndependenceReduction` module remains as a separate composition lemma.
[Constructed bank](../OpenTuring/Theory/NFU/Foundation/FiniteBank.lean) ·
[Reduction](formalization/NFCS149/IndependenceReduction.lean)

## Proof structure

| Layer | Checked statement or construction | Source |
| --- | --- | --- |
| Literal machine | Exact transition table and terminal write/move; blank-start semantics | [Table](formalization/NFCS149/Table.lean), [Machine](formalization/NFCS149/Machine.lean) |
| Startup and native execution | Kernel-checked finite prefix, missing-register installation, unbounded native controller execution | [Boot](formalization/NFCS149/Boot.lean), [PhysicalStartup](formalization/NFCS149/PhysicalStartup.lean), [RegisterCommand](formalization/NFCS149/RegisterCommand.lean) |
| Source search | Literal halting iff the seven-row numerical calculus derives its alarm value | [Calibration](formalization/NFCS149/Calibration.lean) |
| Internal machine calibration | The same halting/derivability equivalence in every PA model, including internal proof codes and running times | [ModelCompleteness](formalization/NFCS149/ModelCompleteness.lean) |
| Forward set interpretation | NF+CS interprets the numerical rows and excludes a literal halt under consistency | [NFModel](formalization/NFCS149/Interpretation/NFModel.lean), [Nonhalting](formalization/NFCS149/Nonhalting.lean) |
| Reverse set interpretation | The readback theory constructs NFU with internal Infinity and full Cantorian Sets, then a fixed-point ZF universe | [NFUCSModel](formalization/NFCS149/Interpretation/NFUCSModel.lean), [FixedZF](../OpenTuring/Theory/NFU/FixedZF.lean) |
| Actual finite evaluation | Uniform internal evaluation of all 32 operation symbols and numerical atom locality | [SupportedAlgebra](../OpenTuring/Theory/NF/FiniteAxioms/Evaluation/SupportedAlgebra.lean), [InternalAtoms](../OpenTuring/Theory/NF/FiniteAxioms/Evaluation/InternalAtoms.lean) |
| Forty clauses | All 22 core and 18 Cantorian clauses hold in the constructed bounded truth set | [WindowSatisfaction](../OpenTuring/Theory/NF/FiniteAxioms/Evaluation/WindowSatisfaction.lean), [FiniteBank](../OpenTuring/Theory/NFU/Foundation/FiniteBank.lean) |
| Internal proof transport | Arbitrary internal finite NF+CS refutations imply readback refutations and literal arithmetic halting | [FiniteBankTransfer](../OpenTuring/Theory/NFU/Foundation/FiniteBankTransfer.lean), [Independence](formalization/NFCS149/Independence.lean) |
| Incompleteness | Negative unprovability under consistency; both directions and both consistent extensions under arithmetic Σ₁ soundness | [Independence](formalization/NFCS149/Independence.lean), [PositiveUnprovability](formalization/NFCS149/PositiveUnprovability.lean) |

The [verification report](docs/verification.md) records which sources and
declarations were checked.

## Reusable library boundaries

Pure-NF import routes do not require the optional Cantorian axiom. Full CS states
that every Cantorian set is strongly Cantorian; it carries no added Choice
or well-orderability premise. The constructible inner-model order used by
the proof is a constructed definable order inside that model.
[NF guide](../OpenTuring/Theory/NF/README.md) ·
[Cantorian definition](../OpenTuring/SetTheory/Cantorian/Basic.lean) ·
[Constructible ladder](../OpenTuring/SetTheory/Classes/ConstructibleLadder.lean)

The neutral `SetTheory` modules provide represented recursion, internally
finite support unions, typed relation constructors, canonical enumerations,
and rigidity transport. The `Theory/NF` modules supply the fixed finite
language and its concrete selectors and clause interpretations. The
`Theory/NFU` modules connect the constructed host universe to the exact
source-bank sentence. Machine bytes, register layouts, replay certificates,
and final machine theorems remain in `NFCS149/`.
[Library guide](../OpenTuring/README.md)

## Package layout and reproduction

The folder uses the same organization as `ZF171/`:

| Directory | Contents |
| --- | --- |
| `data/` | Literal transition table, postfix rows, startup and controller reference data |
| `formalization/` | Lean package, machine proofs, Challenge, Solution, Audit, and comparison metadata |
| `scripts/` | Source/data checks, independent replay, and standalone exporter |
| `docs/` | Architecture, assumptions, provenance, verification, and reproduction |
| `paper/` | Mathematical explanation in TeX |

Use the pinned Lean **4.36.0** toolchain and immutable dependency manifests.
From the repository root:

```sh
(cd NFCS149/formalization && lake exe cache get)
bash check.sh NFCS149
bash check.sh NFCS149 --full
```

Both checks verify the generated controller and macro certificates. The full
check builds `NFCS149`, `Challenge`, `Solution`, and `Audit`; checks every
[public machine consumer](formalization/tests) separately; and compares
the transitive kernel-dependency audit with `docs/axioms.txt`. The final
consumer checks the machine theorem types without supplying a bank proof.
[Check script](scripts/check.sh) · [Final consumer](formalization/tests/IndependenceConsumer.lean)

The eleven comparison contracts cover the machine simulation, consistency
and refutation calibration, unprovability, and consistent extensions.
The allowed kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`.
[Comparison manifest](formalization/comparator.json) · [Audit](formalization/Audit.lean)

The machine and seven postfix rows come from [R. Gutin’s NFCS149](https://github.com/wlad-svennik/notes/tree/20aa5950fc7b6d01b722f1284019f2c3eae1e1a8/nf-cs-bb149).
See [provenance](docs/provenance.md) for the input hashes and
[reproduction](docs/reproduction.md) for the standalone export.
