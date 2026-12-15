# NFU models and the Boolean applicative interpretation

`Semantics` defines the membership language with a separate sethood predicate,
its stratification relation, and the core `SetModel S E` contract. Extensionality
is restricted to objects proved to be sets. The comprehension schema constructs
sets. Neither Infinity nor Cantorian Sets is a field of this model.

For a first-order model use `InhabitedSetModel S E`, which packages the raw
contract and `Nonempty V`. The original `SetModel S E` alone allows `Empty`:
there are no objects to test and no assignments `Nat → Empty` at which to
invoke comprehension. Use `model.withNonempty h` to package existing evidence,
or `model.toSetModel` and `model.nonempty` to recover it. In [Axioms](Axioms.lean),
`inhabitedSetModel_iff_valid_axioms` states exactly nonemptiness and validity
under every assignment, without requiring a typeclass argument. The existing
`setModel_iff_valid_axioms` instead requires `[Nonempty V]`, as does the
Foundation model theorem. [Empty-carrier test](../../../.github/tests/Theory/NFUInhabited.lean)

`ApplicativeComprehension` constructs the core model from a Boolean applicative
context. `Definability` embeds the [shared stratified formula
layer](../../SetTheory/Membership/StratifiedFormulas/Graphs.lean) into NFU syntax without importing
an NF model or its unguarded extensionality. `Operations` proves empty, singleton, pair, and ordered-pair laws
with their necessary sethood evidence. Memberless urelements are not identified
with the Boolean empty set.

## Internal graphs and cardinal operations

`RelationGraph`, `SingletonCardinals`, and `PowerCardinals` instantiate the
shared `NF.HomogeneousGraphs`, `NF.SingletonGraphs`, and `NF.PowerGraphs`
construction interfaces. Those interfaces contain only explicit graph and
comprehension capabilities, and both NF and NFU derive them from their own
model axioms. The guarded power construction retains sethood for each subset.
Pure NF supplies the special case in which every object is a set.

[Type raising](TypeRaising.lean), [closure](Closure.lean) and
[powersets](PowerCardinals.lean) import shared formula builders, not the
pure NF model. In particular [closure formulas](../../SetTheory/Membership/StratifiedFormulas/Closure.lean)
and [relation-image formulas](../../SetTheory/Membership/StratifiedFormulas/RelationImage.lean) are separate
from the NF set-existence proofs. [Consumer](../../../.github/tests/Theory/NFUStratified.lean)
checks this boundary. The separate [finite evaluation bridge](FiniteEvaluationSatisfaction.lean)
and its [finite-bank client](Foundation/FiniteBank.lean) import the pure NF
finite-axiom interpretation; these are not dependencies of the constructions above.

## First-order proof backend

`Syntax` adds checked variable scopes, renaming, universal closure, and their
semantics to the existing NFU formula datatype. `Axioms` specifies membership
implying sethood, set-guarded extensionality, and every closed instance of
stratified comprehension. Its `setModel_iff_valid_axioms` theorem identifies
these axioms with the core semantic interface.
[Syntax](Syntax.lean) · [Core axioms and semantics](Axioms.lean)

`Foundation.Theory` interprets those same formulas in Foundation's ordinary
first-order proof calculus over a finite relational signature. Foundation's
logical equality axioms supply equality. `Foundation.Completeness.complete`
turns validity in all nonempty NFU models into an actual ordinary derivation.
The pure backend imports neither Infinity nor Cantorian Sets.
[Backend syntax](Foundation/Syntax.lean) · [Theory](Foundation/Theory.lean) ·
[Completeness](Foundation/Completeness.lean) ·
[Independent pure consumer and axiom audit](../../../.github/tests/Theory/NFUProofTheory.lean)

`Foundation.Extensions` embeds any closed sentence from the shared membership
language. `Foundation.Infinity` adjoins the exact adjunction-family Infinity
sentence. `Foundation.Cantorian` independently adjoins the neutral component's
full CS sentence. `Foundation.InfinityCS` is the optional named composition,
with an exact model theorem and ordinary completeness theorem.
[Generic extensions](Foundation/Extensions.lean) ·
[Infinity](Foundation/Infinity.lean) · [Full CS](Foundation/Cantorian.lean) ·
[Optional composition](Foundation/InfinityCS.lean)

`Foundation.Symbols`, `Foundation.Coding`, and `Foundation.Primrec` reuse the
shared finite-symbol-table encoding, arithmetic recognition, and primitive
recursive syntax coding. They do not claim that the infinite NFU axiom schema
has already been given an effective presentation. Quoting a finite stock of
ordinary proofs and translating arbitrary internal proof codes are separate
tasks.
[Arithmetic recognition](Foundation/Coding.lean) ·
[Primitive recursive syntax](Foundation/Primrec.lean) ·
[Extension consumer and axiom audit](../../../.github/tests/Theory/NFUProofExtensions.lean)

The resulting injections, inverse graphs, singleton lifts, cancellations,
powerset lifts, and singleton/powerset exchange are witnessed by internal sets.
`CardinalOperations` proves the typed Cantor diagonal inequality. `PowerRemoval`
uses a spare source point to remove one target point from an injection; its
underlying graph construction is shared in `NF.GraphRemoval`.

## Infinity

`NFU.applicative_infinity` in `Infinity` proves
`Membership.AdjunctionInfinity (BooleanMembership.Membership ctx)` from the
Boolean applicative laws alone. This sentence requires an internal family that
contains every memberless object, is closed under adjoining one member, and
omits every universal object. An externally infinite carrier is not substituted
for this internal statement.

The proof is divided into independently checkable constructions:

- `FiniteInduction` and `FiniteComparison` derive stratified finite-set induction
  and internal injection comparison under denial of that exact Infinity sentence.
- `TowerClosure` constructs five least internal families by comprehension and
  proves their restricted induction and inversion rules.
- `TowerOperations` and `TowerRelation` supply all actual graph operations, base
  cardinal facts, and stratified definitions used by the neutral
  `SetTheory.Cardinal.ExponentialTower` argument.
- `TowerTerminal` derives the last tower size below a suitable bound using the
  finite-induction principle and `PowerRemoval`.
- `PowerBounds` proves `P(σ²U) ≼ σ²U` in the core NFU model.
- `FunctionBounds` constructs actual application graphs and an internal injection
  `σ²U ≼ P³U` in the Boolean applicative model. Application is compiled through
  finite typed expressions; it is not assumed to be a membership-language symbol.
- `Infinity` applies the neutral five-residue contradiction to those constructions.

## Cantorian Sets

`ApplicativeCantorian` is a separate optional consumer of the shared
`SetTheory.Cantorian` definitions. Its hypotheses include the additional
readback law used to construct canonical singleton graphs. It proves full CS,
with no small-cardinal restriction. `CantorianDescent` transports strong
Cantorianity down singleton images using actual internal graphs.

The Infinity module imports neither `ApplicativeCantorian` nor the CS sentence
or extension modules. It also imports neither the pure-NF Infinity proof nor ZF
or Foundation arithmetic. The consumer fixture
[`.github/tests/Theory/NFUInfinity.lean`](../../../.github/tests/Theory/NFUInfinity.lean)
checks these import boundaries and the unconditional Infinity theorem. The
shared exact axiom audit is
[`.github/tests/Integration/SourceInterfaceAssumptions.lean`](../../../.github/tests/Integration/SourceInterfaceAssumptions.lean).

## Fixed graph types and ordinary ZF

`PointedGraphs` constructs types of internally well-founded pointed graphs
using represented bisimulations. `GraphTypes` proves extensionality and
internal well-foundedness of graph membership. Internal well-foundedness
requires a minimal element only for a nonempty represented collection;
no externally well-founded carrier or arbitrary external induction is assumed.
[Pointed graphs](PointedGraphs.lean) · [Graph membership](GraphTypes.lean)

`GraphRaising` constructs the six-level type-raising operation and its exact
membership law, injectivity, and gluing witnesses. For a represented
collection of graph types invariant under raising, `graph_glue_stable`
gives a fixed root with exactly those members. Setwise invariance does
not by itself say that the members are fixed. For an extension that can
prove hereditary fixedness, `stableFixed_iff_fixedMembers` converts it to
the pointwise fixedness needed by the rank and projection proofs, and
conversely. Neither direction of this equivalence requires CS.
[Stable gluing](GraphCollections.lean) · [Hereditary fixedness](FixedPoints.lean)

The optional finite singleton cycle in `NF.CantorianCycle`, its canonical
lifting, and `CantorianRaising` give the represented periodic map used by
`GraphStableFixed`. The latter proves pointwise fixedness of stable,
transitive collections of graph types from full CS.
[Raising and gluing](GraphRaising.lean) · [Periodic construction](CantorianRaising.lean) ·
[Stable fixedness](GraphStableFixed.lean)

`RankComparison`, `GraphRanks`, `RankLifting`, and `RankInitiality` construct
rank comparison by quantifying over internal closed relation graphs. Each
induction predicate has an explicit stratified definition. `CantorianRanks`
discharges the stable-fixedness prerequisite and proves both rank initiality
of the fixed points and projection of actual homogeneous relations over them.
The fixed domain itself is not claimed to be a stratified-definable ambient set.
[Rank comparison](RankComparison.lean) · [Rank initiality and projection](CantorianRanks.lean)

`FixedTuples`, `TupleTraces`, and `FormulaTraces` construct an ambient set
representing the truth of every ordinary membership formula on finite tuples
of fixed points. Boolean connectives use comprehension and quantifiers use
the proved projection theorem. `FixedSchemas` proves Separation and partial
Replacement for every homogeneous ambient reader, including all those formula
traces. For Replacement it restricts the domain by projection and chooses
least-rank values; rank initiality makes these values fixed. It does not assume
that all ambient outputs of a reader are fixed or that the relation is total.
[Tuple traces](TupleTraces.lean) · [Formula interpretation](FormulaTraces.lean) ·
[Actual schemas](FixedSchemas.lean)

`FixedInfinity` needs only the inhabited core model and adjunction Infinity.
Fresh-root extensions of internally supported graphs yield successors.
The least generated collection is stable, so `fixedInfinity_of_adjunctionInfinity`
glues it to a fixed inductive graph type. Zero is fixed, and the successor
of a fixed element is fixed by uniqueness and preservation of successor
under raising. This gives `fixed_inductive_of_adjunctionInfinity` on the
fixed subtype without first proving that every member is fixed.
[Core construction](FixedInfinity.lean) · [Independent consumer](../../../.github/tests/Theory/NFUFixedInfinity.lean)

`GraphNaturals` supplies the stronger, pointwise conclusion
`GraphNaturalCollection.fixed` under CS.
`FixedZF.fixed_zf` combines the core inductive-set proof with the actual
operations, schemas, and Foundation to prove
`Theory.ZF.Model model.FixedMembership`. It assumes only core NFU, full CS,
and adjunction Infinity. The target is the existing complete ordinary ZF axiom
predicate, including both schemas with arbitrary finite parameters.
[Graph naturals](GraphNaturals.lean) · [ZF assembly](FixedZF.lean)

The neutral `Membership.OmegaFromInfinity` module assembles the least
inductive set; the named `Theory.ZF.Adapters.Construction` assembles the
existing ZF axiom predicate from explicit capabilities. Neither adds a Choice
axiom. The independent `NFUFixedZF` consumer checks the final interpretation.
[Least omega](../../SetTheory/Membership/OmegaFromInfinity.lean) ·
[ZF assembly adapter](../ZF/Adapters/Construction.lean) ·
[Consumer](../../../.github/tests/Theory/NFUFixedZF.lean)

## First-order classes with class parameters

[FixedCodes](FixedCodes.lean) defines extensional binary classes by homogeneous
ambient readers. `FixedRelations` constructs complement, converse, intersection complement,
and relational composition. `RelationTraces` interprets the existing
`SquareRepresentation.RelationFormula` syntax with arbitrary such class atoms.
The resulting `fixedSquareContext` has actual Separation and Replacement for
this expanded language, using the preexisting library contract.
[Relations](FixedRelations.lean) · [Relational formula traces](RelationTraces.lean)

For a supplied stratified predicate P, `graph_class_representation_of_definable`
glues all graph types satisfying P. Membership in the resulting graph type
means equality to the raise of a selected type. On a fixed input, injectivity
of raising reduces this to P itself. This proof needs neither CS nor rank
overspill. Its raw representative need not be fixed; it may represent a proper
class. The same construction applies to a supplied tuple trace via
`tupleTrace_class_representation_core`. The stronger requirement of a *fixed*
representative restricted to a bounded rank segment is separate:
`GraphClassRepresentation.graph_bounded_trace` uses rank initiality.

`ClassComprehension.fixed_class_comprehension` applies this construction to each
first-order relational formula with any finite set parameters and represented
class atoms. These formulas quantify over the fixed set domain; the theorem
does not assert comprehension for formulas quantifying over all classes.
[Raw representatives](GraphCollections.lean) · [Bounded traces](GraphClassRepresentation.lean) ·
[Class comprehension](ClassComprehension.lean) ·
[Independent consumer](../../../.github/tests/Theory/NFUClasses.lean)

`RawRelationCodes` reads any raw ambient object as a binary class using
graph membership and fixed ordered pairs. `fixedRelation_code_exists_core`
supplies a raw graph-type representative for every admitted binary class.
The resulting surjection proves universal and existential quantifier
equivalences between these classes and raw objects. This does not collect
all classes into a set or assert comprehension for class-quantifying formulas.
The import needs neither CS nor Infinity.
[Core coding](RawRelationCodes.lean) · [Consumer and exact axiom audit](../../../.github/tests/Theory/NFURawRelationCodes.lean)

The same consumer tests `Type` and `Type u`. Its consolidated test IDs are:
- `fixture:Theory/NFURelationCodes.lean` → `fixture:Theory/NFURawRelationCodes.lean`
- `clean:nfu-relation-codes` → `clean:nfu-raw-relation-codes`

## Coherent recurrent patterns

`RecurrentPatterns.coherent_recurrent_pattern` constructs one ambient trace
class for a represented binary class `B(x,ξ)`. For every fixed set `J` and
every ordinal `β` of the fixed domain, it produces an ordinal `ξ > β` whose
column agrees with that one trace on every member of `J`.

The set-indexed part is reusable outside NFU. In
`SetTheory.Classes.RecurrentPatternBounds`, `patternBound_exists` uses
Replacement on the internal powerset of a domain to collect the least stopping
ordinals of its nonrecurrent patterns. `recurrent_patterns_on_family` applies
Replacement once more to bound all these bounds for an internal set of domains.
No class-length choice sequence is selected. All ordinals, patterns, powersets,
and indexing families are objects of the square context.
[Syntax and definitions](../../SetTheory/Classes/RecurrentPatternSyntax.lean) ·
[Set-indexed bounds](../../SetTheory/Classes/RecurrentPatternBounds.lean)

The NFU adapter represents the good-pattern condition by an actual homogeneous
formula. Every fixed rank segment supplies a good witness using that
set-indexed theorem. Graph-rank overspill produces a raw index coherent across
all fixed test sets. A recovered raw pattern lies below its fixed domain in
rank and is therefore fixed, so its recurrence reader has the required
ordinary meaning. `coherent_recurrent_class` also supplies the result as a raw
graph-type class representative. These theorems require core NFU and full CS;
they import neither the Infinity construction nor the fixed ZF assembly.
[Coherence proof](RecurrentPatterns.lean) ·
[Generic consumer](../../../.github/tests/SetTheory/RecurrentPatterns.lean) ·
[NFU consumer](../../../.github/tests/Theory/NFURecurrentPatterns.lean)

## Class partition and constructible preparation

`Partition.fixed_partition_zero` and `fixed_partition_succ` instantiate the
generic class partition proof in the actual fixed universe. A sample has an
internal order-isomorphism graph to its size ordinal. The successor theorem
holds at any internal index. `fixed_partition_numeral` iterates it over standard
numerals; it does not assert induction on a class-quantifying predicate for
every internal natural.
[Generic partition](../../SetTheory/Classes/Partition.lean) ·
[NFU instance](Partition.lean) · [Exact audit](../../../.github/tests/Integration/ClassPartitionAssumptions.lean)

`ConstructibleClasses.fixed_constructible_samples_common_bound` constructs one
ordinal containing constructible samples of every internal finite length,
including nonstandard lengths. Their actual order-isomorphism graphs are also
constructible. The proof uses induction with fixed class parameters and
Replacement of the least ordinal bounds over internal omega.
[Generic bound](../../SetTheory/Classes/HostedSampleBounds.lean) ·
[Constructible instance](ConstructibleClasses.lean)

`Preparation.fixed_constructible_preparation` gives one nonzero ordinal that
works for every pair of constructible function graphs, assuming the partition
property at the successor of the requested sample size. It produces two sets
and a dividing ordinal. The first set has arbitrarily long internally finite
constructible samples below the dividing ordinal and makes the first function
homogeneous when its values lie in the palette. The second has the same sample
property above the dividing ordinal and makes the admitted parts of the second
function's values agree. The admitted relation is a represented class whose
sections have set bounds; its parameters need not belong to the constructible
host.
[Two-stage argument](../../SetTheory/Classes/PreparationTwoStages.lean) ·
[Uniform preparation](../../SetTheory/Classes/Preparation.lean) ·
[NFU instance](Preparation.lean)

The least-pair step uses the actual constructible global order. Its predecessor
sets carry ordinal collapse graphs in the host. These graphs remain valid in
the ambient model by transitive-class absoluteness and therefore rank new
subsets defined with ambient class parameters. The proof applies ambient
Separation to those subsets. It does not assume that such subsets belong to
the constructible host or apply its pure leastness theorem to an expanded
language.
[Order transfer](../../SetTheory/Classes/TransitiveClassOrder.lean) ·
[Constructed host](../../SetTheory/Classes/ConstructiblePreparation.lean) ·
[Consumer](../../../.github/tests/Theory/NFUPreparation.lean) ·
[Exact audit](../../../.github/tests/Integration/ClassPreparationAssumptions.lean)

These model constructions are semantic components. Transferring internal proof
codes or proving a concrete machine's independence requires the separate
syntax, interpretation, and execution theorems used by that machine.

## Fixed source syntax and finite proof stock

The source-language partition formula quantifies raw codes for classes and
agrees with the semantic partition property at every internal natural index
of the fixed ZF universe. Its zero and successor sentences have actual
ordinary NFU + Infinity + CS proofs. Arithmetic uses the existing omega
interpretation in that same fixed universe.
[Partition syntax](Foundation/PartitionSyntax.lean) ·
[Calibration](Foundation/PartitionSemantics.lean) ·
[Source proofs](Foundation/PartitionProofs.lean) ·
[Fixed arithmetic](Foundation/FixedArithmetic.lean)

`ArithmeticStock.currentStock` contains sixteen proved source sentences:
fourteen arithmetic and graph sentences, and the two partition sentences.
`FiniteSatisfaction` gives one source formula for bounded satisfaction of
the forty literal NF+CS clauses and proves its exact numerical reading.
`FiniteEvaluationPreparation` constructs the actual two-stage preparation
in the constructible host of the fixed-point universe. The supported-tower
client constructs the common truth, finite supports, and admitted canonical
index agreement. `FiniteEvaluationSatisfaction.fixed_finite_satisfaction`
then supplies a truth witness for every internal cutoff from the partition
property at height `10 * cutoff + 16`. `Foundation.FiniteBank.proves_bank`
derives the exact displayed source sentence in `withInfinityCS`, with no
bank or satisfaction premise.
[Finite stock](Foundation/ArithmeticStock.lean) ·
[Bounded satisfaction](Foundation/FiniteSatisfaction.lean) ·
[Constructed satisfaction](FiniteEvaluationSatisfaction.lean) ·
[Source bank theorem](Foundation/FiniteBank.lean) ·
[Exact source audit](../../../.github/tests/Theory/NFUSourceFiniteBank.lean)

`PartitionNumerals.calculationSentences` is a separate, literal seventeen-sentence
stock used for uniform closed-number calculations. Every sentence has an ordinary
NFU + Infinity + CS proof. In any ambient model of IΣ₁, its internal proof system
proves the partition predicate and existence of a value at every internal numeral,
functionality of that value, addition and multiplication at arbitrary internal
arguments, and every true strict comparison of such arguments. The source
interpretation keeps its arithmetic-domain guard; it does not assert that all
ambient objects are numbers. The printer's inductions are on internally coded
proofs, so the arguments need not be standard natural numbers.
[Generic printer](../../Arithmetic/Interpretation/NumeralPrinter.lean) ·
[Actual finite calculation stock](Foundation/NumeralStock.lean) ·
[Exact assumption audit](../../../.github/tests/Integration/NFUNumeralCalculationAssumptions.lean)

`FiniteReadingStock` adds fixed polynomial-coherence, order-to-membership,
and forty clause-reading theorems to that literal calculation stock. Every
listed sentence has an ordinary NFU + Infinity + CS proof, and its internal
axiom recognizer is the library's actual finite-list recognizer.
`ClauseDischarge.read_clause` proves every numerically bounded clause
instance in that internal source calculus from a represented cutoff and a
fixed bounded-satisfaction witness. The four numeric input witnesses are
constructed and discharged. Its resulting matrix is exactly the numeric
atomic replacement used by the Herbrand proof transport, including the
extra support terms. This result assumes no bound on the external size of
the internal numeric values.
[Literal reading stock](Foundation/FiniteReadingStock.lean) ·
[Atom and matrix transport](Foundation/FiniteMatrixReading.lean) ·
[Clause discharge](Foundation/ClauseInstances.lean) ·
[Exact assumption audit](../../../.github/tests/Integration/NFUFiniteClauseAssumptions.lean)
