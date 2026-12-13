# Assumptions in the set-theory and arithmetic APIs

## Lean axioms

The table records the exact transitive Lean axiom dependencies expected by the representative regression audit. From the root Lake project, run `lake env lean .github/tests/SetTheory/AssumptionReport.lean` after building the imports. The check compares the *exact* set for each listed declaration. The component-wide audit described below is a separate check. For a published machine theorem, use the machine’s own `formalization/Audit.lean`. [Audit source](../.github/tests/SetTheory/AssumptionReport.lean)

| Declarations | Lean axioms |
| --- | --- |
| `DerivabilityData.no_proof_of_internal_consistency`, `ArithmeticReading.Represents.extension` | None |
| `Pairing.mem_pair`, `Unions.mem_union` | `Classical.choice` |
| `SquareContext.rank_exists`, `SquareContext.cardinal_exists_of_wellOrder`, `ClassUpdate.class_recursion_of_wellOrdering` | `propext`, `Classical.choice`, `Quot.sound` |
| `TransitiveClass.subset_iff`, `TransitiveClass.transitive_iff` | None |
| `BinaryHistory.haltingHistoryAt_isSigmaOne`, `sigma1Halts_isSigmaOne`, `haltsWithin_isSigmaOne`, `ZFModel.pureSchemas` | `propext`, `Quot.sound` |
| `BinaryHistory.haltsWithin_iff`, `eval_finBinaryHalting_pad`, `ZF.numerical_bound_of_unprovable_nonhalting` | `propext`, `Classical.choice`, `Quot.sound` |
| `Membership.allPowers_exists`, `Membership.hierarchy_agreement`, `ZFModel.rank_exists`, `ZFModel.rank_unique` | `propext`, `Classical.choice`, `Quot.sound` |
| `initialOrdinal_of_wellOrder`, `recursion_of_definable_selector` | `propext`, `Classical.choice`, `Quot.sound` |
| `I3.Membership.models_withI3_iff`, `I0.models_properUltrapower_iff`, `ArithmeticCalibration.neg_unprovable` | `propext`, `Classical.choice`, `Quot.sound` |
| `hasI3_iff_witness` | None |
| `Witness.preserves_finite_formula`, `choiceSetup_of_countable_model` | `propext`, `Classical.choice`, `Quot.sound` |

Choosing a Lean inhabitant of the carrier or selecting a witness to the existence of a pair can introduce `Classical.choice` in this report. To prove Choice **in the set model**, one must construct an internal graph that chooses from each member of an arbitrary internal family. The named ZFC adapter obtains that graph from `ordinary.choice`; the generic square and guarded arithmetic contexts do not require it. [Audit source](../.github/tests/SetTheory/AssumptionReport.lean) · [ZFC adapter](SetTheory/ExpandedZFCContext.lean)

## Component-wide audit

After building the library, run `lake env python3 .github/audit/module_contracts.py`.
This audits every exported declaration in every `OpenTuring.*` component, including
transitive Lean axioms, and writes a signature report under `.lake/reports`.
The permitted Lean axioms are `propext`, `Classical.choice`, and `Quot.sound`;
any additional axiom fails the audit. Lean 4.36's exported axiom metadata is
loaded explicitly, so erased proof bodies are not interpreted as axiom-free.
The representative exact-axiom checks above remain a separate regression check.
[Audit driver](../.github/audit/module_contracts.py) ·
[Lean metadata inspection](../.github/audit/ModuleContracts.lean)

The report records the defining module and readable Lean type of every exported
declaration, as well as declaration kinds, universe parameters, structural type
hashes, exposed definition hashes, unsafe/partial flags, alias targets, and private
constants appearing in public types. It also records each module's actual exported
imports, instance registrations and priorities (including scoped instances), simp
sets, reducibility attributes, and syntax registrations. Metadata comes from the
owning module, so unrelated imports in an audit batch cannot register an instance
on its behalf. The report detects changes to these exported contracts; it is not a
proof of behavioral equivalence for arbitrary elaborators or opaque implementations.

The audit reads compiled artifacts. Build the selected components before running
it. The review diff uses structural hashes to detect type changes and shows the
old and new Lean types when available. Format 4 baselines without readable types
remain comparable. Pass `--catalog PATH` to write a Markdown catalog of the
selected declarations and their Lean axioms.
[Metadata regression tests](../.github/audit/tests/check_module_contracts.py)

The `kind` field describes the exported `ConstantInfo` form, not the source keyword.
For example, the proved `PartialRun.advance_append` theorem is exported with an
axiom-form constant after its proof body is erased. Its recorded transitive
dependencies are still `propext` and `Quot.sound`. The audit uses `collectAxioms`
and the serialized dependency extension, rather than counting axiom-form exports
as new assumptions. [Theorem source](Machine/PartialRun.lean) ·
[Audit implementation](../.github/audit/ModuleContracts.lean)

`--baseline FILE` strictly compares the audited components with an earlier report.
Reports distinguish a complete library audit from an explicit module selection.
Selected comparisons exclude unrequested modules; a partial baseline reports
uncovered current modules explicitly, and strict comparison rejects that gap.
`--report-only-diff` writes a declaration-level review diff without requiring beta
compatibility aliases. CI requests a successful publication artifact for the exact
base commit first. If it is missing, CI can use a first-parent ancestor after
checking that only documentation changed. If neither artifact is available, CI
tries to build and audit an isolated checkout of the exact base. The job summary identifies any fallback
and the current report and review diff are retained for 90 days. A missing,
expired, inaccessible, or differently versioned baseline is reported explicitly;
it does not count as an unchanged interface. Full compilation and axiom audits
still run. Generated snapshots are build artifacts, not checked-in source files.
[Baseline retrieval](../.github/audit/contract_baseline.py) ·
[Publication workflow](https://github.com/jamesyc/OpenTuring/blob/main/.github/workflows/check.yml)

`python3 .github/ci/check_library.py` checks every component's source imports,
including missing modules, cycles, external providers, and declared dependency
layers. Named theory adapters have explicit exceptions. The source graph check
also checks that caller imports resolve to maintained source files, even when a
deleted component has a stale compiled artifact. It is an architecture check;
Lean compilation and the axiom audit check proofs.
[Import checker](../.github/ci/check_library.py) ·
[Layer policy](../.github/ci/import_layers.json)

## Object-theory assumptions

| Construction or conclusion | What the caller supplies |
| --- | --- |
| Pair, union, and definable subsets | `Pairing.pair` takes `Pairing` alone, and `Unions.union` takes `Unions` alone. Ordinary ZF supplies both and the pure membership schemas, including set parameters. `ModelWithSchemas` accepts separate formula classes for Separation and Replacement. For an expanded language, specify which predicates may occur in each schema. Interpreting an extra symbol adds no schema instances on its own. [Membership capabilities](SetTheory/Membership/Context.lean) · [ZF client](../.github/tests/SetTheory/ZFRank.lean) · [Schema examples](../.github/tests/Logic/SchemaLanguages.lean) |
| Rank existence and uniqueness | Pure Replacement and set operations construct the powerset update. Pure Separation, Replacement and minima for internal subsets of the successor ordinal give rank existence in both ordinary ZF and recovered squares. Ordinary ZF supplies minima through Foundation. The square adapter uses the ordinal order. Agreement on a transitive domain needs extensionality, pure Separation and internal minima. [Construction](SetTheory/Membership/RankExistence.lean) · [Agreement](SetTheory/Membership/Hierarchy.lean) |
| Injections and cardinal representatives | `MutuallyEmbeddable` means there are two internal injection graphs, one in each direction. The square API uses the same `MutuallyEmbeddable` name. A supplied ordinal representative and pure Separation suffice for minimization. In a Foundation ZF model, a definable internally well-ordering relation on the *particular set* supplies the representative. The square theorem `cardinal_exists_of_wellOrder` takes a well-order of one set. The all-sets version takes `ChoiceFunctions`. [Neutral comparisons](SetTheory/Membership/Cardinal.lean) · [Well-orderable sets](SetTheory/Order/WellOrderableCardinal.lean) · [All-sets corollary](SetTheory/Order/Cardinal.lean) |
| Recursion with several possible outputs | In ZF, a definable function selecting a valid next output gives a transfinite recursion. The square construction first bounds the ranks of candidate outputs, then uses a well-order on the bounding stage. Its AC corollary takes `ChoiceFunctions` to supply those orders. The separate pointed ω-DC sentence concerns a sequence over the model’s own ω from a specified start. An indexed DC principle needs its own statement and calibration. [Definable selection](SetTheory/Recursion/DefinableSelection.lean) · [Rank bounds](SetTheory/Recursion/BoundedSelection.lean) · [AC corollary](SetTheory/Choice/ClassRecursion.lean) · [Pointed ω-DC](SetTheory/Choice/FromChoice.lean) |
| Large-cardinal theory packages | Supply the base axiom set and the named additional sentence or schema. `I0.Foundation.withI0`, `I3.Membership.withI3`, and `Berkeley.Membership.withBerkeley` accept arbitrary bases in their respective backends. Optional `I0.Membership`, `I3.Foundation`, and `Berkeley.Foundation` modules provide the other backend. Model decomposition states the meaning of each union; consistency transfer and interpretations between packages require separate proofs. ZF and ZFC are separate named presets. The Berkeley ZF preset adds no Choice axiom. Named equational calibration theorems retain their explicit ZFC prerequisites. [I₀ Foundation](Theory/I0/Extension.lean) · [I₀ membership](Theory/I0/Membership.lean) · [I₃ membership](Theory/I3/Model.lean) · [I₃ Foundation](Theory/I3/Foundation.lean) · [Berkeley membership](Theory/Berkeley/AxiomSemantics.lean) · [Berkeley Foundation](Theory/Berkeley/Foundation.lean) · [ZF preset](Theory/I0/ZF.lean) · [ZFC preset](Theory/I0/ZFC.lean) |
| Calibrating an I₃ witness | A ZF model and a witness to the coded I₃ axiom suffice to prove preservation of each fixed finite-variable formula. The theorem accepts a carrier in any universe and requires no separate `Nonempty` argument: the supplied witness provides its seed. The proof constructs internal rows and assignments in that model. The axiom itself quantifies over all its internal syntax codes. [Finite syntax calibration](Theory/I3/FiniteSyntax.lean) |
| Amenable order for equational interpretations | The shared setup for the forward equational interpretations takes a countable ZFC + I₃ model with an enumeration. It extends the model by an order with minima on definable classes and supplies schemas in the expanded language. The resulting rank and embedding data support both the original and guarded equations. [Choice-sensitive setup](Theory/I3/ChoiceSetup.lean) |
| Gödel’s second incompleteness theorem | The implicational argument needs consistency, the derivability conditions and a diagonal sentence. To identify its conclusion with consistency for a particular proof predicate, calibrate the box to that predicate. The arithmetic transfer takes an effective Δ₁ companion extending IΣ₁, consistency transfer, absorption of translated proofs and the implication specific to the machine claim. [Abstract proof](Logic/SecondIncompleteness.lean) · [Arithmetic transfer](Logic/ArithmeticCalibration.lean) |
| Arithmetic truth | Choose the source theory, syntax and interpretation of the relevant arithmetic sentences. Σ₁ soundness concerns that fragment. Consistency rules out a derivation of falsity. Full soundness and existence of an ω-standard model are separate hypotheses. `ArithmeticReading` accepts an arbitrary `Assignment V E` type and internal semantics; `ofDomain` specializes it to assignments in a supplied subtype. The guarded reading takes membership operations, an internal omega object, and admitted schemas through `GuardedArithmeticBase` and `GuardedArithmeticModel`; it has no `toZF` obligation. `Arithmetic.OmegaZF` constructs these capabilities from ZF; `Arithmetic.OmegaZFC` separately adds the Choice adapter. For an ordinary ZF model the reading uses pure schemas. When formulas mention an extra predicate, expanded schemas are explicit. The Foundation and guarded readings have equivalent carriers, and transporting an assignment along this equivalence preserves evaluation of every formula in the shared Σ syntax. [Arithmetic-reading contract](Logic/Membership/ArithmeticSoundness.lean) · [ZF adapter](Arithmetic/OmegaZF.lean) · [Choice adapter](Arithmetic/OmegaZFC.lean) · [Agreement](SetTheory/Arithmetic/OmegaAgreement.lean) |

The theory-neutral [`Logic.AxiomSet`](Logic/AxiomSet.lean) operations `extend`,
`adjoin`, and `map` manipulate axiom predicates on supplied syntax. They add no
ZF or Choice assumptions. Primitive set axioms, Separation and Replacement
constructors, and their scope and evaluation proofs belong to
[`SetTheory.Axioms`](SetTheory/Axioms.lean),
[`.Scope`](SetTheory/Axioms/Scope.lean), and
[`.Semantics`](SetTheory/Axioms/Semantics.lean); the
[named ZF predicate](Theory/ZF/Axioms.lean) selects them explicitly.
Membership completeness and the Henkin equality quotient require
[`Theory.EqualityDerivations`](Logic/Membership/EqualityDerivations.lean),
so equality may be derived from the chosen theory instead of required as literal
axiom membership. [Completeness hypotheses](Logic/Completeness.lean)

### Definable calculi and effective presentations

`Internal.Tait.IntLogic V` defaults to a Σ₁ provability predicate. A calculus
can instead use a first-order formula with parameters in the arithmetic model.
Its translation theorems use full PA
induction. The effective-enumeration interface separately requires a
parameter-free Σ₁ presentation equivalent to that predicate. A calculus built
from `ProvRules` has its original Σ₁ presentation; a general definable calculus
must supply the additional witness. This requirement belongs to the effective
enumeration interface and is not an extra hypothesis of a machine theorem.
[Internal calculus](Calculus/SevenHead/Internal/Tait/Kernel.lean) ·
[Effective interface](Calculus/SevenHead/Internal/Tait/EffectiveTheory.lean)

`Arithmetic.EffectivePresentation` specifies an enumeration correct on standard
sentence codes. `ofDeltaOne` requires an existing Δ₁ definition of the axiom
set and uses its positive half. [CertifiedPresentation](Arithmetic/Presentation/Certified.lean)
instead takes a Δ₁ checker with a properness proof over IΣ₁ models and an
equivalence on standard sentence codes. The arithmetic companion uses a proof of
the translated sentence as its witness. Both presentations give the same ordinary
derivations before and after Craig padding by syntactic axiom replacement through Foundation's strong-cut
operation (`original_le_padded`, `padded_le_original`, and `padded_derives_iff`).
These declarations do not by themselves implement proof-code validation or
decoding. The separate `ProofCompiler.bySearch` construction takes an executable
source decoder to unique conclusions, an executable target checker, a sentence
translation, and correctness and computability proofs for these functions.
Ordinary derivation preservation proves that its search for a target proof
terminates. This supplies a total computable compiler on standard natural
numbers; it assumes no object theory and supplies no complexity bound.
Correctness at nonstandard codes remains an independent `InternalCorrectness`
obligation. The certificate and padded-axiom formulas have their own model-level
theorems under IΣ₁; these are distinct from an internal proof-code translation.
[Effective presentation](Arithmetic/Presentation/Effective.lean) ·
[Craig padding](Arithmetic/Presentation/CraigPadding.lean) ·
[Search construction](Logic/ProofTransfer/Search.lean) ·
[Transfer contracts](Logic/ProofTransfer.lean)

### What the I₀ sentence expresses

Over a Foundation model of ZF, `models_properUltrapower_iff` identifies truth of the encoded sentence with the existence of a `HasProperUltrapower` witness, in both directions. The witness gives an even ordinal λ, an ordinal κ ∈ λ, the lower level $V_\lambda$ and the carrier $X = V_{\lambda+1}$. An ultrafilter on the constructible subsets of the carrier and its local collapses represent the class map on L(X) by the relation `MapAt`. The map fixes X, λ and every ordinal below κ, and moves κ. Properness requires the graph of its restriction to $V_\lambda$ to belong to L(X). The stage clause checks elementary restrictions using the model’s own codes.

From that witness, `HasProperUltrapower.class_map` proves totality, unique images in L(X), and the critical-point action. On the resulting class of constructible points, `Witness.classMap_elementary` proves preservation and reflection of each ordinary first-order formula with parameters. Its proof uses cofinality and bounded elementarity. The converse in the sentence calibration starts from the full witness, including its properness, collapse and stage data. Recovering those data from other presentations of an external elementary class embedding would require a further theorem. [Calibration](Theory/I0/ProperUltrapower.lean) · [Witness fields](Theory/I0/Witness.lean) · [Class action](Theory/I0/ClassMap.lean)

[Iteration](Theory/I0/Iteration/Witness.lean) uses the same witness. The theorem
`restricts_iff` relates the two graph encodings, so iteration adds no second
properness assumption.

### Capabilities below full PA

The six operation laws have one backend-independent owner,
`OpenTuring.Arithmetic.OperationLaws`; the named-syntax `ArithmeticLaws` and mathlib
`BasicLaws` are specializations of this record. `model_of_capabilities` constructs
the selected-induction model from elementary laws and precisely that induction
family. `ClassicalProof.Arithmetic.ModelTheory` transfers named-syntax capabilities
without importing the full-PA algebra or coding modules. The empty-induction
fixture needs no `FormulaInduction` instance, and the induction-only transfer
needs no elementary-law instance. [Shared operation laws](Arithmetic/OperationLaws.lean) ·
[Weak model assembly](Arithmetic/Model/Theory.lean) ·
[Named bridge](ClassicalProof/Arithmetic/ModelTheory.lean) ·
[Consumer](../.github/tests/Arithmetic/WeakModelAssembly.lean)

`ClassicalProof.Arithmetic.ArithmeticLaws` provides successor injectivity, nonzero
successors, and the addition/multiplication recursion equations. It does not
include a predecessor axiom and is not labelled Robinson Q.
`FormulaInduction M admitted` separately supplies induction for a selected class
of named formulas; `FormulaInduction.restrict` restricts that class. `PAModel`
combines the arithmetic laws with induction for every formula.
`ClassicalProof.Arithmetic.Transport` transfers the supplied structure, laws,
selected induction family, and formula evaluation to `PAM M`; the algebraic
instances, division, pairing, and sequence coding remain in the separate full-PA
`Models` module. [Interfaces](ClassicalProof/Arithmetic/Syntax.lean) ·
[Capability transport](ClassicalProof/Arithmetic/Transport.lean) ·
[Full PA models](ClassicalProof/Arithmetic/Models.lean) ·
[Weak consumer](../.github/tests/Arithmetic/WeakNamedArithmetic.lean)

In the mathlib first-order backend, `Arithmetic.Model.BasicLaws` states the six
elementary laws, and `InductionFamily` selects formulas with an explicit parameter
count. `withInduction family` assembles their theories; `PA` specializes it to
all formulas. The basic laws do not include a predecessor axiom. These interfaces
permit selected induction assumptions, while the existing internal proof-code
developments retain full PA wherever their theorem statements require it.
[Basic laws](Arithmetic/Model/BasicLaws.lean) ·
[Induction families](Arithmetic/Model/Induction.lean) ·
[Theory assembly](Arithmetic/Model/Theory.lean) ·
[PA specialization](Arithmetic/Model/PA/Axioms.lean)

### Independent schema languages and optional Choice

`Schemas.restrict` takes one inclusion for Separation and one for Replacement.
`ModelWithSchemas.restrict` preserves the base while restricting either language,
and `mapBase` changes only the base. `Square.Context` defines the choice-free
`SquareContext`; `SetContextWithChoice` adds `ChoiceFunctions` explicitly.
`Choice.ClosedSelection` has no set-theory assumption. The single
`pointed_of_closed_selection` proof requires Z and constructs the sequence over
the model's own omega. `Choice.FromChoice` separately supplies selection from
object-theoretic AC over ZF. [Schema interface](SetTheory/Membership/Context.lean) ·
[Square interface](SetTheory/Square/Context.lean) ·
[Dependent choice](SetTheory/Choice/DependentChoice.lean)

`Choice.Foundation.withPointedDC` and `Choice.Membership.withPointedDC` adjoin the
same pointed-DC sentence in the two syntax backends over arbitrary bases. The
membership translation preserves closure. Its syntactic model decomposition
accepts an arbitrary membership relation and requires no ZF assumption.
Calibration to `PointedDC` in either backend explicitly assumes a nonempty
Foundation model of Z for the internal functions and omega objects.
[Foundation sentence](SetTheory/Choice/PointedSentence.lean) ·
[Membership translation and calibration](SetTheory/Choice/Membership.lean)

`GuardedArithmeticModel` accepts independent Separation and Replacement families.
Selecting the omega domain and quoting guarded syntax work with those supplied
families. The current square-based arithmetic operations still use the full
expanded language: `fullSchemas` requires an explicit inclusion into each
supplied family before this construction is available. These interfaces do not
claim that arbitrary selected schemas prove total arithmetic. The carrier and
parameter universes are independent. [Guarded model](Arithmetic/OmegaContext.lean) ·
[Domain](Arithmetic/OmegaDomain.lean) ·
[Higher-universe consumer](../.github/tests/Arithmetic/GuardedUniverses.lean)

`Forcing.Semantics` supplies membership, refinement and a condition-indexed
edge relation. `Forcing.Language` gives scoped formulas for refinement and
edges. The formulas use expanded syntax with ground parameters and an empty
extra predicate. The scope and evaluation theorems require neither Choice nor
coverage. For the amenable order construction, `GenericOrder.covers` requires
the class of conditions covering a given parameter to be ground definable.
The ZFC adapter proves this separately in `covers_ground_definable`. The
amenable order theorem still assumes a countable ZFC model.
[Forcing descriptors](SetTheory/Forcing/Language.lean) ·
[Translation](SetTheory/Forcing/ForcingTranslation.lean) ·
[Class adapter](SetTheory/Forcing/ClassForcing.lean) ·
[ZFC adapter](SetTheory/Forcing/ZFC.lean)

`FirstOrder.MembershipInterpretation.Description k` supports an arbitrary finite
parameter context. Its one translation recursion and evaluation theorem allow
interpreted equality to identify distinct ambient points. No injectivity of the
representative projection is assumed. The owner requires a membership structure,
not a named ZF theory. [Generic interpretation](FirstOrder/MembershipInterpretation.lean) ·
[Two-parameter quotient consumer](../.github/tests/FirstOrder/MembershipInterpretation.lean)

`Membership.ScopedFormula.eval` uses only a finite assignment and does not assume
a nonempty carrier. The optional Foundation model comparisons do require
`Nonempty V`. `FiniteSymbolTable` supplies ordered symbol data and encoding;
arithmetic recognition is separate `FiniteSymbolTable.Recognition` evidence.
These import boundaries concern available definitions and hypotheses, not a
claim that every downstream proof uses a weak arithmetic or set theory.
[Finite-assignment semantics](Logic/Membership/ScopedFormula.lean) ·
[Foundation comparison](Logic/Membership/Foundation/Scoped.lean) ·
[Symbol tables](FirstOrder/FiniteSymbolTable.lean) ·
[Arithmetic recognition](FirstOrder/FiniteSymbolTable/Arithmetic.lean)

`CounterExpr inputs`, natural evaluation, and syntactic closedness are available
from `Search.CounterExpressions`, whose only OpenTuring import is native
Cantor pairing. `Search.Arithmetic.CounterExpressions` separately supplies
arithmetic graphs and evaluation in an IΣ₁ model. The shared syntax imposes no
model or induction hypothesis. [Native syntax](Search/CounterExpressions.lean) ·
[Arithmetic adapter](Search/Arithmetic/CounterExpressions.lean)

### Internal machine histories and proof search

The [seven-head proof compiler](Theory/ZF/ORear/SevenHead/Compiler.lean) assumes
a model of full PA. Its conclusion is an internal O’Rear natural deduction
of falsity, with proof length measured in that model.
[History construction](SetTheory/Arithmetic/InterpretedRun.lean) uses a PA
model, an interpretation of its numbers and operations, extensionality,
pairing and pure Replacement. [The Foundation adapter](Theory/ZF/InterpretedHistory.lean)
supplies these from a nonempty ZF model. Neither object-language Choice
nor external standardness of the natural numbers is required.

[Internal Hilbert proof induction](Arithmetic/NativePA/Hilbert.lean) assumes
full PA and definability of the invariant. Its axiom predicate is supplied
separately. [Register halting](Arithmetic/NativePA/RegisterHalting.lean)
requires definable register coordinates. [Transposition](Calculus/CGB2/Transpose.lean)
preserves distinct labels in PA. [Relabeling](Calculus/CGB2/Relabel.lean)
uses full PA and a definable naming function. Its constructor equations
do not imply that this function is injective.
[Distribution](Calculus/CGB2/Distribution.lean) derives A16 and the invariance
rules using classical propositional logic, generalization and the stated
distribution scheme for a single binder. It assumes no commutation law for that binder.
[Guarded hull transfer](Calculus/GuardedHull/Transfer.lean) uses ordered A7
and modus ponens to combine the three separate premises. Its induction
requires a definable invariant in full PA. It assumes no implication
from a ZF refutation to a guarded hull derivation.
[The marked interpretation](Calculus/GuardedHull/Refutation.lean) transfers
an internal CGB2 refutation to a definable target with the guarded bundle
in a PA model. The split adapter supplies that bundle from separate rules.
Both require the first label to differ from the other two. The latter
two labels may coincide. [Native validity](Calculus/GuardedHull/Semantics/Hull.lean)
uses a host set interpretation and a [witness hull](SetTheory/Hulls/Witness.lean).
Selecting witnesses in Lean adds no Choice axiom to the object theory.
The canonical extension uses Zorn’s lemma in Lean. The object theory
remains unchanged. Validity in every canonical world is equivalent to the
target predicate, so induction is applied only to definable statements
about codes. No standardness of the model’s natural numbers is required.

[The internal Hilbert compiler](ClassicalProof/Arithmetic/Internal/Hilbert.lean)
uses PA induction on a definable target predicate. The bundled target
assumes exchange and the original gate. The shifted target requires the
witness-quantified hull, membership vacuity, quantified congruence and
closure of vacuity under quantification. These are target proof rules.
[Comparison](Calculus/CGB2/Comparison.lean) uses the equality witness and
pointwise membership transport without requiring vacuity of inequality.
[The two refutation codes](Theory/ZF/ORear/Internal/RefutationCodes.lean)
are equivalent as provability targets in models of full PA. The proof
translates a refutation through ZF internally. It assumes neither ZF
consistency nor the existence of a ZF model.

### Generic membership laws and shared coding

[`MembershipClosed`](SetTheory/Classes/MembershipClosed.lean) gives the subset and
transitivity equivalences from closure under membership alone. Neither nonemptiness
nor a model of ZF is needed. The [history complexity proof](Arithmetic/Model/BinaryHistory/Complexity.lean)
checks a syntactic grammar, independently of any model or induction scheme.

[Bounded execution](Arithmetic/Model/BinaryHistory/Bounded.lean) assumes a PA
model and an external natural number as the time bound. The model can have
nonstandard numbers. [History transport](SetTheory/BinaryHistory.lean) needs
only a membership relation and preservation of the local predicates.
[The numerical-bound theorem](Theory/ZF/Independence/NumericalBounds.lean)
uses completeness for ordinary ZF, a native proof of nonhalting and the
unprovability of the corresponding nonhalting sentence in ZF. It requires no
object-language Choice or separate soundness assumption.

`Membership.Subset.refl`, `Membership.Subset.trans`, `WellOrderOn.restrict`,
`WellOrderOn.asymm`, and the value/function/nesting laws of `Membership.Restricts`
require only the displayed membership and order relations. The subset
antisymmetry and restriction uniqueness laws additionally require extensionality.
They require no Pairing, Power Set, Separation, Replacement, Choice, or square
representation. [Capabilities](SetTheory/Membership/Context.lean) ·
[Restriction laws](SetTheory/Membership/GraphRestriction.lean)

`Membership.graph_of_definable` keeps extensionality, Pairing and pure
Replacement explicit. Its single-valuedness premise is local to the supplied
domain. `PureBinary.restrictDomain` justifies the restriction used by the proof;
`Replacement.onDomain` instead takes restriction closure explicitly when the
admitted predicate family is arbitrary.
[Graph construction](SetTheory/Membership/DefinableGraphs.lean)

`Coding.FormulaWords`, `Coding.FormulaArguments`, `Coding.SetSatisfaction`,
`Coding.FormulaWordPrefix`, and `Coding.FormulaWordConstructors` share their Z
implementation. `Coding.RelativizedWord` and `Coding.TruthRelativization` retain
ZF. The finite-fragment encoder itself requires Z and uses the same
encoded-predicate type and Foundation formula induction; graph decoding is a
separate ZF adapter in `Coding.DecodedElementarity`. [Shared encoding](SetTheory/Coding/FoundationFormulaEncoding.lean) ·
[Finite-fragment adapter](SetTheory/Coding/FiniteFormulaEncoding.lean)

`RankMapLaws.identity_of_finite` states the four map-preservation laws and the
definability of its fixed-point predicate explicitly, over the same native ZF
cumulative hierarchy used by both adapters. No truth representation or graph
constructor is part of that interface.
[Shared rank induction](SetTheory/Rank/FiniteRigidity.lean)

`Coding.AssignmentCode` is relation-parametric and universe-polymorphic.
`Coding.FoundationOperations.setOperations` derives its operation contract from
Z; `Coding.ElementarySets` and `Coding.ElementaryOrdinals` use Z as well.
`Coding.SetElementarity.ordinal_formula_eval`, in `Coding.OrdinalFormula`,
requires a transitive subtype and only `SetStructure` as an ambient class assumption.
These contracts do not acquire Choice or Replacement from a rank-model import.
[Assignment capabilities](SetTheory/Coding/AssignmentCode.lean) ·
[Foundation adapter](SetTheory/Coding/FoundationOperations.lean) ·
[Ordinal formula](SetTheory/Coding/OrdinalFormula.lean)

The relative-constructible stage predicate, closure proofs and ordinary/finite
formula clients share `Classes.RelativeConstructibleSemantics` and
`Classes.RelativeConstructibleStages`. The finite subset adapter converts syntax
with `MembershipFragment.toFormula_eval`. These hierarchy constructions retain
their displayed ambient ZF assumptions; syntax conversion itself requires only
a membership structure. No object-model Choice principle is added by that
conversion.
[Hierarchy semantics](SetTheory/Classes/RelativeConstructibleSemantics.lean) ·
[Stage laws](SetTheory/Classes/RelativeConstructibleStages.lean) ·
[Finite subset adapter](SetTheory/Classes/FiniteConstructibleSubsets.lean) ·
[Syntax equivalence](FirstOrder/MembershipFragment.lean)
