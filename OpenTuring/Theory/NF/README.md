# Pure NF

The pure-NF entry point is `OpenTuring.Theory.NF.Semantics`. Its imports contain
no Cantorian-set definitions or CS sentence. `Stratification` and `Axioms` can
be imported separately for syntax-only clients. The optional graph and
Cantorian constructions below retain that distinction.

| Module | Contract |
| --- | --- |
| [`Stratification`](../../Logic/Stratification.lean) | Integer type assignments for the shared membership syntax. |
| [`Axioms`](Axioms.lean) | Extensionality, scoped stratified comprehension, and the calculus's logical equality axioms. |
| [`Semantics`](Semantics.lean) | Exact model characterization and universal-set, empty-set, pair, and ordered-pair existence. |
| [`FiniteBasis`](FiniteBasis.lean), [`FiniteBasis.Comprehension`](FiniteBasis/Comprehension.lean) | Thirteen finite elementary requirements and the actual structural derivation of every stratified comprehension instance. |
| [`FiniteAxioms.Core`](FiniteAxioms/Core.lean) | Twenty-two concrete elementary clauses, explicit equality quotient, and construction of the finite basis. |
| [`FiniteAxioms.Cantorian`](FiniteAxioms/Cantorian.lean) | Optional eighteen-clause extension deriving full CS, separately from the pure core. |
| [`FiniteAxioms.Syntax`](FiniteAxioms/Syntax.lean), [`FiniteAxioms.Satisfaction`](FiniteAxioms/Satisfaction.lean) | The literal forty first-order sentences and their exact correspondence with the clause records. |
| [`FiniteAxioms.CoreConsequences`](FiniteAxioms/CoreConsequences.lean), [`CoreCompleteness`](FiniteAxioms/CoreCompleteness.lean) | Pure NF semantic consequence and external LK derivations from the twenty-two clauses, without the CS interpretation. |
| [`FiniteAxioms.Derivations`](FiniteAxioms/Derivations.lean) | Adds external LK derivations for the forty-clause extension and re-exports the pure route. |
| [`FinitePresentation.Syntax`](FinitePresentation/Syntax.lean), [`FinitePresentation.Semantics`](FinitePresentation/Semantics.lean) | Sixteen fixed pure-membership axioms and exact equivalence with the full NF model interface. |
| [`FinitePresentation.WK.Internal`](FinitePresentation/WK/Internal.lean) | Code-preserving transport of arbitrary internal proofs of the finite membership presentation into WK22. |
| [`FinitePresentation.WK.CantorianInternal`](FinitePresentation/WK/CantorianInternal.lean) | Separate optional CS extension and arbitrary internal proof/refutation transport into WK40. |
| [`FiniteBasis.TermCompiler`](FiniteBasis/TermCompiler.lean) | Executable scoped first-order comprehension terms and exact evaluation correctness from finite stratification certificates. |
| [`Definability`](Definability.lean) | Finite typed interfaces to actual stratified formulas, with Boolean operations, quantification, parameters, and comprehension. |
| [`StratifiedGraphs`](../../SetTheory/Membership/StratifiedFormulas/Types.lean), [`StratifiedDefinability`](../../SetTheory/Membership/StratifiedFormulas/Graphs.lean) | Graph formulas and finite-arity predicate composition, without importing NF model axioms. |
| [`Graphs`](Graphs.lean), [`Definability`](Definability.lean) | Inverse set graphs and set existence by NF comprehension; re-export the corresponding formula layers. |
| [`Operations`](Operations.lean), [`Closure`](Closure.lean) | Elementary set operations and least internal closure under a definable relation. |
| [`FiniteCardinal`](FiniteCardinal.lean) | Zero, successor classes, the least natural-class set, and internal finite-set induction. |
| [`FiniteCardinal.Comparison`](FiniteCardinal/Comparison.lean) | Internal injection comparison and finite-family maxima. |
| [`CardinalDescentOperations`](CardinalDescentOperations.lean) | Singleton and powerset covariance, reflection, exchange, and typed Cantor diagonalization. |
| [`Infinity`](Infinity.lean) | The universal set is not internally finite, derived from pure NF. |
| [`FunctionChart`](FunctionChart.lean) | An extensional chart from a definable homogeneous pair, independently of the finite-cardinal construction. |
| [`FiniteCardinal.Chart`](FiniteCardinal/Chart.lean) | Unconditional construction of the typed extensional chart from a pure NF model. |
| [`NaturalSystem`](NaturalSystem.lean), [`Naturals`](Naturals.lean) | A stratified Peano-domain interface and its actual finite-cardinal construction from NF. |
| [`Iteration`](Iteration.lean), [`PrimitiveRecursion`](PrimitiveRecursion.lean) | Least internal iteration graphs, inversion, totality, uniqueness, and homogeneous recursion. |
| [`Arithmetic`](Arithmetic.lean), [`PAInduction`](PAInduction.lean) | Actual addition/multiplication, the six arithmetic operation laws, and induction for every named PA formula. |
| [`ArithmeticReading`](ArithmeticReading.lean), [`ArithmeticSoundness`](ArithmeticSoundness.lean) | A fixed closed membership translation of bounded arithmetic, its actual finite-cardinal interpretation in every NF model, and a separate standard Σ₁-soundness definition. |
| [`Cantorian`](Cantorian.lean) | Pure-NF singleton-image existence and consequences for the independent Cantorian predicates. No CS axiom is imported. |
| [`CantorianSets`](CantorianSets.lean) | Optional composition of NF with the independent full CS sentence. |
| [`CantorianCycle`](../../SetTheory/Graphs/SingletonLifting/Cycles.lean), [`CantorianLifting`](../../SetTheory/Graphs/SingletonLifting/Cantorian.lean) | Optional finite-period singleton-cycle and canonical-lifting constructions over the shared graph capabilities. |

## Optional finite singleton cycles

The optional singleton-cycle modules use the generic `SingletonGraphs E`
capabilities, so the same proved construction is usable by NF and NFU clients.
`cycle_strongCantorian` takes a positive finite period, disjoint successive
singleton layers, and an internal bijection closing the cycle. Full CS and
the constructed finite union yield a canonical singleton graph on the first
layer. No arbitrary type-raising map is postulated as a represented function.
[Cycle construction](../../SetTheory/Graphs/SingletonLifting/Cycles.lean) · [Canonical lifting](../../SetTheory/Graphs/SingletonLifting/Cantorian.lean)

## Stratification

`StratifiedAt types p` assigns integer labels to free de Bruijn indices. An
equality requires equal labels. Membership requires the right label to be one
greater than the left label. Each quantifier selects a label for its new bound
variable; distinct binders need not select the same label. `Stratified p`
existentially quantifies the assignment. Quantifiers continue to range over
the entire membership structure.

`stratifiedAt_rename` pulls labels back through any index map. Preservation of
the existence of a stratification is provided for injective maps by
`Stratified.rename`. `StratifiedAt.subst` requires the substituted variable to
have the removed binder's label. Identifying variables without this condition
can turn `x ∈ y` into the unstratified `x ∈ x`.

The module also proves scope locality, invariance under a common type
translation, preservation under shifts and universal closure, and exclusion
of the Russell comprehension body. These are syntax theorems, independent of
model existence. [Source](../../Logic/Stratification.lean)

## Axioms and models

`SetAxiom` consists exactly of extensionality and universally closed,
scope-checked stratified comprehension instances. Slot zero holds the element
variable, with parameters in the following slots. `comprehensionFormula`
inserts the resulting set in a fresh slot; `eval_comprehension` checks that
the body's evaluation is independent of that fresh variable.

`Axiom` adds the four ordinary logical equality sentences used by the shared
natural-deduction calculus, which has no primitive equality rules. They hold
for every membership relation under ordinary equality. `axiom_closed` and
`equalityDerivations` supply the closed-theory and equality contracts.
[Axiom selection](Axioms.lean)

`SetModel E` requires a nonempty carrier, extensionality, and comprehension
for precisely those stratified membership formulas. The theorem
`setModel_iff_assignmentValid` identifies it with the displayed axiom
predicate. None of its fields assumes Choice, CS, ZF Separation, Replacement,
or Foundation. No theorem here asserts that such a model exists.
[Exact model interface](Semantics.lean)

## Definability and internal set constructions

`Definable E types P` carries an actual shared membership formula, parameter
assignment, stratification witness, and exact semantic equivalence. It is
not a new comprehension schema. Its combinators translate variable labels,
rename variables when their labels agree, and form Boolean combinations and
quantifiers. Independent parameter lanes allow the same ambient set to be
used at different labels in distinct formulas without asserting a type
changing identity. `Definable.set_exists` invokes only the comprehension
field of `SetModel`. [Implementation](Definability.lean)

The neutral [`Membership.Closure`](../../SetTheory/Membership/Closure.lean)
contract defines a generated set by inclusion, closure, and leastness among
internal sets. `SetModel.generated_exists` constructs that set when the
relation is stratified definable. Its induction principle therefore applies
to actual internal subsets or to predicates supplied with a definability
witness; it does not assume that every external subset is represented.
[NF construction](Closure.lean)

## Finite cardinals and Infinity

The finite-cardinal representation starts with the singleton containing the
empty set. A successor class contains precisely the fresh one-point
extensions of members of its predecessor. The natural-class set is the
least internal set containing zero and closed under this successor.
`SetModel.finiteCardinal_exists` constructs all three objects from NF.
[Neutral contracts](../../SetTheory/FiniteCardinal.lean) ·
[Construction and induction](FiniteCardinal.lean)

`Finite E domain a` means that `a` belongs to a class in this internal
natural-class set. It does not identify the members of a possibly
nonstandard model with externally finite sets. The development proves
finite-subset closure, removal, disjointness of natural classes, internal
injection comparison, and a maximum for a nonempty internally finite family
of internally finite sets. Each induction predicate is an actual internal
set or has an explicit stratification witness.
[Subsets](FiniteCardinal/Subset.lean) ·
[Removal and disjointness](FiniteCardinal/Removal.lean) ·
[Comparison and maxima](FiniteCardinal/Comparison.lean)

`SetModel.universal_not_finite` proves Infinity without adding an axiom or
model field. Its cardinal operations are represented by actual set graphs.
They include reflection through singleton images, covariance of powersets,
the exchange bijection between the singleton image of a powerset and the
powerset of a singleton image, and the typed Cantor diagonal theorem
`powerset_not_injects_singletons`.
[Singleton operations](SingletonCardinals.lean) ·
[Powerset operations](PowerCardinals.lean) ·
[Diagonal theorem](CardinalOperations.lean)

The three-tag descent is separated into a neutral cardinal argument and an
NF realization. The latter uses three internal sets, their least-closure
characterization, and explicit definability proofs for the uniqueness and
shift induction predicates. Assuming the universal set finite supplies a
finite maximum for the internal untagged set; the descent theorem contradicts
that maximum. No unrestricted induction on external predicates is used.
[Neutral descent](../../SetTheory/Cardinal/TaggedDescent.lean) ·
[Least relation](TaggedClosure.lean) ·
[Actual cardinal relation](CardinalTaggedRelation.lean) ·
[Final Infinity proof](Infinity.lean)

## Extensional applicative chart

`SetModel.extensionalChart_exists` constructs a typed extensional applicative
chart from `SetModel E` alone. Infinity first yields an internal injection
of the universe into itself omitting a marker. The homogeneous pairing
construction and a definable bijection onto the set of total function
graphs then yield application with type profile `(function,input,output) =
(1,0,0)`. The chart represents internally coded total homogeneous graphs;
it does not assert representation of every external function on the model.
[Finite-cardinal bridge](FiniteCardinal/Chart.lean) ·
[Homogeneous pair](HomogeneousPair.lean) ·
[Function chart](FunctionChart.lean)

The intermediate theorems `extensionalChart_of_homogeneousPair` and
`extensionalChart_of_universeInjection` remain available with their explicit
prerequisites. They let other NF developments supply those constructions
without importing the Infinity proof. The applicative algebra and the
additional Cantorian arguments are separate clients of the chart.

## Internal arithmetic and full PA

`NaturalSystem` is the small interface used by arithmetic recursion. Its
successor has a homogeneous graph; its induction field accepts only
stratified-definable predicates. `SetModel.naturalSystem_exists` and the
selected `SetModel.naturalSystem` construct this interface from the actual
finite-cardinal domain, using the proved Infinity theorem. No arithmetic
model is added to `SetModel`. [Interface](NaturalSystem.lean) ·
[Construction](Naturals.lean)

`Iteration` defines the least graph by quantifying over internal graph
objects that contain the initial pair and are closed under the step.
Homogeneous comprehension proves its exact one-step decomposition. Peano
induction then proves totality and uniqueness for every internal natural
number. `PrimitiveRecursion.recurse` selects that unique value, with zero as
its explicitly defined value outside the domain, and proves a homogeneous
graph and the two recursion equations. This argument includes nonstandard
internal naturals; it does not replace them by external iterations.
[Neutral iteration contract](../../SetTheory/Membership/Iteration.lean) ·
[Graph construction](Iteration.lean) ·
[Function extraction](PrimitiveRecursion.lean)

`NaturalSystem.add` and `.mul` instantiate this recursion. Their values lie
in the natural domain on natural inputs. The subtype operations satisfy
the shared `OpenTuring.Arithmetic.OperationLaws` interface. The generic
[`HomogeneousFunction`](../../Logic/StratifiedDefinitions/HomogeneousFunctions.lean) combinators then supply
stratified definitions for arithmetic terms and guarded formula semantics.
`NaturalSystem.paModel` proves the existing named `PAModel` interface,
including induction for every `PAFormula`. Applied to `model.naturalSystem`,
it gives this internal arithmetic model from pure NF alone.
[Operations](Arithmetic.lean) ·
[Named structure](PA.lean) ·
[Guarded semantics](PASemantics.lean) ·
[Formula induction](PAInduction.lean)

`arithmeticSentence` compiles an arbitrary closed bounded arithmetic sentence
to one closed membership sentence independent of a chosen model. Its
existentially quantified parameters describe the uniquely specified empty
set, zero cardinal, and natural domain. The operation formulas describe the
same internal recursion already proved above. `arithmeticSentence_eval`
identifies its truth with truth in the actual internal PA model for every NF
model, without a standardness assumption. The theory-independent compiler
in `Logic.Membership.ArithmeticTranslation` takes scoped relational operation
templates and proves correctness by structural recursion.
[Formula constructors](ArithmeticFormula/Sentence.lean) ·
[Reading](ArithmeticReading.lean) ·
[Independent consumer](../../../.github/tests/Theory/NFArithmeticReading.lean)

`SigmaOneSound T` is the explicit standard arithmetic soundness hypothesis
for translated sentences certified by the positive syntactic `IsSigmaOne`
grammar. That grammar is a sufficient Σ₁ criterion, not a normalizer. The
library proves that the soundness hypothesis implies consistency and excludes
derivations of translations false in the standard natural numbers. It neither
asserts that NF is sound nor supplies a reverse proof-code calibration.
[Soundness](ArithmeticSoundness.lean)

## Foundation arithmetic and effective companions

`ArithmeticInterpretation.Templates` gives fixed membership formulas for
the canonical finite-cardinal domain, zero, one, addition, multiplication,
and order. `ArithmeticInterpretation.Reading` proves the direct reading in
the already constructed PA model. No arithmetic model, operation law,
induction scheme, or Cantorian-set axiom is an additional input.
[Fixed templates](ArithmeticInterpretation/Templates.lean) ·
[Actual model reading](ArithmeticInterpretation/Reading.lean)

The generic `Arithmetic.Interpretation.TotalizedDirect` adapter represents
an ambient object by itself on the interpreted domain and by zero outside
that domain. Its formulas are fixed by the direct templates. This supplies
the total-domain interpretation expected by the existing proof-code
transport library; the original natural-number domain is unchanged.

For any actual `Δ₁` presentation `U` extending the finite NF backend,
`companion U` reuses the existing certified Craig-padded arithmetic
companion. `companion_extends_pa` derives its PA base,
`companion_consistent` transfers source consistency, and
`internal_refutation` converts arbitrary internally coded companion
refutations into source refutations. The marker and interpretation facts
are proved, rather than supplied as new hypotheses.
[Companion assembly](ArithmeticInterpretation/Companion.lean)

`BoundedSentences` proves that this companion's Foundation reading is
equivalent to the existing `arithmeticSentence` reading of every bounded
closed arithmetic sentence. Both positive and negative source proofs are
absorbed by the companion. This is a syntax and proof-transport theorem;
it does not assert any machine-specific independence result.
[Exact sentence bridge](ArithmeticInterpretation/BoundedSentences.lean) ·
[Pure-NF consumer and exact axiom audit](../../../.github/tests/Theory/NFArithmeticInterpretation.lean)

## Graphs and singleton images in pure NF

`SetModel.inverseGraph_exists` constructs the set of reversed Kuratowski
pairs in any supplied graph. The accompanying `inverseBijection_exists`
uses the generic internal-graph inverse theorem. Both existence and the
full graph specification are proved from stratified comprehension.
[Construction](Graphs.lean)

`SetModel.singletonImage_exists` constructs the set of singleton sets of
members of a supplied set. The generic Cantorian component then gives
`SetModel.stronglyCantorian_implies_cantorian`. Conversely, a supplied
internal bijection from the singleton image to the original set yields
Cantorianity through `SetModel.cantorian_of_reverseBijection`, which first
constructs its inverse set graph. These theorems assume pure NF only.
[Pure-NF client](Cantorian.lean) ·
[Generic definitions](../../SetTheory/Cantorian/README.md)

## Finite elementary presentation

`FiniteBasis E` contains thirteen explicit elementary requirements, including
extensionality, singleton and pair laws, intersection and complement, typed
relation lifts, a slice operation, converse, the singleton class, and the
subset relation. It has no comprehension field. The relational compiler
constructs domain, range, composition, and normalized typed relations from
those operations. Its coordinate graphs encode each finite environment with
the exact number of singleton shifts required by its type assignment.
[Finite requirements](FiniteBasis.lean) ·
[Derived relations](FiniteBasis/Relations.lean) ·
[Assignment codes and projections](FiniteBasis/Assignments.lean)

`TypeAnnotatedFormula.reverse_valid_auto` computes reverse singleton counts
from the existing finite integer stratification certificate. The formula
compiler recurses on that certificate and derives its exact satisfaction
set. A fixed-parameter slice followed by singleton preimages yields the
unary comprehension instance. `FiniteBasis.setModel` therefore proves the
full existing NF interface from the thirteen requirements.
[Reverse types](ReverseStratification.lean) ·
[Formula compiler](FiniteBasis/FormulaCompiler.lean) ·
[Comprehension](FiniteBasis/Comprehension.lean)

The twenty-two elementary clauses in `FiniteAxioms.Core` use an explicit
equality predicate. Only singleton and unordered pairing are required to
respect that predicate as operations; other witnesses are selected from
quotient representatives. `CoreLaws.nfModel` proves that their extensional
quotient is a pure NF model. The optional eighteen Cantorian clauses
construct singleton images and canonical singleton graphs on that same
quotient, yielding `CantorianLaws.nfCSModel`. These semantic theorems do not
stand in for arithmetic proof-code transport.
[Core clauses and quotient](FiniteAxioms/Core.lean) ·
[Optional CS clauses](FiniteAxioms/Cantorian.lean) ·
[Combined interpretation](FiniteAxioms/Interpretation.lean)

`Signature.ofCore` requires only the eighteen binary operations used by
the twenty-two clauses, the distinguished constant and the two predicates.
It pads unused slots with the constant to keep `coreTheory_subset` literal.
This is not a model of the extension by construction.
[`OperationTag`](FiniteAxioms/OperationTag.lean) records the fixed slot
assignments used by the syntax and signature; changing a number changes
the presentation's wire format.

The finite theories also have literal Foundation syntax, with separately
enumerated twenty-two-clause and forty-clause axiom lists. Their native
equality predicate is an ordinary binary relation symbol. The exact
satisfaction theorem connects all forty formulas to the finite clause
records, including models where that predicate identifies distinct elements.
The library's existing completeness theorem then gives actual external LK
derivation preservation. It does not supply correctness for nonstandard
arithmetic proof codes.

[Literal syntax](FiniteAxioms/Syntax.lean) ·
[Exact satisfaction](FiniteAxioms/Satisfaction.lean) ·
[Finite theories](FiniteAxioms/Theory.lean) ·
[External derivations](FiniteAxioms/Derivations.lean)

The structural comprehension construction is also reified as scoped
first-order terms. `FiniteBasis.Reified.witness` takes a finite certificate
and returns a term whose arity is exactly the number of parameters.
`witness_scoped_spec` proves its membership meaning by the already verified
finite-operation compiler. This pure-NF term language and compiler do not
import the Cantorian clauses.

[Operation terms](FiniteBasis/Terms.lean) ·
[Scoped term compiler](FiniteBasis/TermCompiler.lean)

The terms are lowered to the literal finite signature, and the resulting
comprehension witnesses are proved correct in every native core model.
This proof preserves the distinction between fully specified operations and
partially specified lift/converse operations: normalization guards supply
the exact domain on which each partial clause applies. It does not assert
unstated congruence for arbitrary native functions.

The finite signature now has arithmetic recognition formulas and both
finite theories have Foundation `Δ₁` axiom predicates. Generic term/predicate
template interpretation separately transports actual LK proof trees by
structural recursion. These checked standard constructions are separate
from a correctness theorem for arbitrary internal arithmetic proof codes.

[Literal term lowering](FiniteAxioms/TermCompilation.lean) ·
[Raw-model witness theorem](FiniteAxioms/NativeCompiler.lean) ·
[Finite arithmetic recognizers](FiniteAxioms/Coding.lean) ·
[Generic proof-tree transformation](../../FirstOrder/TemplateProof.lean)

The five fixed NF axiom certificates now have explicit finite-core LK proof
values. The equality derivations use the displayed e1/e2/e3 clauses, and
extensionality uses the m1 difference witness. These finite templates are
constructed by propositional decomposition and explicit quantifier rules;
they do not use completeness. The existing arithmetic proof-coding library
then validates their fixed proof codes in every IΣ₁ model. Their universal
forms can be instantiated with arbitrary internal term codes.

The uniform full-schema comprehension proof compiler remains separate from
these fixed-axiom results. The optional CS sentence now also has an actual
fixed proof and its quoted arithmetic validity. The pure fixed-axiom route
is independent of Cantorian semantics and of the optional NF+CS model
interpretation.

[Fixed NF axiom derivations](FiniteAxioms/FixedAxiomDerivations.lean) ·
[Internal proof values and specialization](FiniteAxioms/FixedAxiomInternalization.lean) ·
[Syntax-only membership translation](FiniteAxioms/MembershipTranslation.lean)

## Fixed membership theory and arbitrary internal proofs

`FinitePresentation.axioms` is a literal list of sixteen closed membership
sentences: four logical equality axioms, extensionality, and eleven fixed
stratified comprehension instances. The witnesses from those instances
construct `FiniteBasis`, which derives every NF comprehension instance.
Thus `FinitePresentation.model_iff` identifies exactly the original NF
models. The optional `FinitePresentation.Cantorian` module adds one full-CS
sentence. Completeness gives exact closed-sentence derivability and
consistency equivalence for both presentations.
[Fixed sentences](FinitePresentation/Syntax.lean) ·
[Model equivalence](FinitePresentation/Semantics.lean) ·
[Pure derivability equivalence](FinitePresentation/Completeness.lean) ·
[Separate CS extension](FinitePresentation/Cantorian.lean)

The Foundation backend contains twenty-one axioms, including its five
logical equality sentences; with CS the list has twenty-two. It uses the
existing `Theory.Δ₁.ofList` recognizer. For an arbitrary internal axiom code,
`FirstOrder.FiniteTheoryCoding.mem_class_iff` produces a member of the actual
finite standard list whose numeral is that code.
[Foundation theory](FinitePresentation/Foundation/Theory.lean) ·
[Literal arithmetic checker](FinitePresentation/Foundation/Coding.lean)

The source and WK languages assign the same numeric codes to equality and
membership, and the source has no function symbols. The proved translation
therefore preserves formula codes. Fixed WK proofs of the source axioms are
obtained from the actual quotient interpretation, then quoted by the
library's proof-coding theorem. The generic relational inclusion proves
typing, negation, shifts, substitution, and sequent identities for arbitrary
internal codes, and applies the existing internal derivation induction.
`WK.internal_refutation` and its optional CS counterpart consequently
transport internal refutations to WK22 and WK40. The finite selection of
standard axiom proofs uses completeness; the arbitrary-code transport is
proved inside arithmetic and is not inferred from external completeness.
[Code identities](FinitePresentation/WK/Coding.lean) ·
[Generic internal transport](../../FirstOrder/RelationalCodeInclusion/Proofs.lean) ·
[Pure endpoint](FinitePresentation/WK/Internal.lean) ·
[Optional CS endpoint](FinitePresentation/WK/CantorianInternal.lean)

## Optional full CS extension

Import `OpenTuring.Theory.NF.CantorianSets` only when the additional axiom is
needed. `withCS` is the specialization of
`OpenTuring.SetTheory.Cantorian.withAxiom` to `NF.Axiom`, implemented using
`AxiomSet.adjoin`. The CS sentence and its evaluation belong to the independent
[`SetTheory.Cantorian`](../../SetTheory/Cantorian/README.md) component.

`CSModel E` extends the pure-NF model with the semantic full-CS statement.
`csModel_iff_assignmentValid` proves the exact equivalence with a nonempty
model of `withCS`. `CSModel.cantorian_iff_stronglyCantorian` uses the new field
in one direction and the pure-NF construction in the other.
`nf_consistent_of_withCS` transfers consistency down to the base theory; it
does not transfer unprovability to the extension. [Composition](CantorianSets.lean)

These interfaces provide semantic model consequences and a uniform closed
arithmetic translation. Clients supply a selected machine's arithmetic
sentence and prove its standard execution meaning. Correctness of an
internal proof compiler and a full independence theorem require their own
constructions and transfer theorems.

## Adding a different axiom

The [Quine atom consumer](../../../.github/tests/Theory/NFQuineAtom.lean)
uses the same `AxiomSet.adjoin` with `NF.Axiom` and a different closed
sentence: some set has itself as its only member. It imports neither
Cantorian predicates nor CS. The generic
[extension lemma](../../Logic/Membership/Extensions.lean)
and the interpretation of that sentence give both directions of the model
equivalence: a nonempty model of the extended theory is exactly an NF
model satisfying `∃ a, ∀ x, E x a ↔ x = a`. This neither asserts existence
or independence nor transfers any NF+CS finite presentation to a new axiom.

## Reproduction and import boundaries

From the repository root with Lean 4.36.0:

```sh
lake build +OpenTuring.Theory.NF.CantorianSets
lake build +OpenTuring.Theory.NF.FiniteCardinal.Chart
lake env lean .github/tests/Theory/NF.lean
lake env lean .github/tests/Theory/NFSingletons.lean
lake env lean .github/tests/Theory/NFCS.lean
lake env lean .github/tests/Theory/NFQuineAtom.lean
lake env lean .github/tests/Theory/NFInfinity.lean
lake env lean .github/tests/Theory/NFArithmetic.lean
lake env lean .github/tests/Theory/NFPA.lean
lake env lean .github/tests/Theory/NFArithmeticReading.lean
lake env lean .github/tests/Integration/NFArithmeticReadingAssumptions.lean
lake env lean .github/tests/Theory/NFFiniteProofs.lean
lake env lean .github/tests/Integration/NFFiniteProofAssumptions.lean
lake build +OpenTuring.Theory.NF.FinitePresentation.WK.CantorianInternal
lake env lean .github/tests/Theory/NFFinitePresentation.lean
lake env lean .github/tests/Integration/NFFinitePresentationAssumptions.lean
lake env lean .github/tests/Integration/SourceInterfaceAssumptions.lean
```

The [NF-only consumer](../../../.github/tests/Theory/NF.lean) rejects imports
of every Cantorian module. The [singleton consumer](../../../.github/tests/Theory/NFSingletons.lean)
permits the generic predicates but rejects the CS sentence and extension.
The [NF+CS consumer](../../../.github/tests/Theory/NFCS.lean) checks the optional
composition. The [Infinity consumer](../../../.github/tests/Theory/NFInfinity.lean)
checks unconditional Infinity and chart existence while rejecting the CS
sentence, its extension, and ZF. The exact axiom audit permits only `propext`, `Classical.choice`,
and `Quot.sound`; there are no custom axiom declarations in these components.
