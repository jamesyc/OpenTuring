# Assumptions in the logic, arithmetic, and execution APIs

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

The finite source interfaces, terminal replay, and NF model interfaces have a
separate exact regression check. Run
`lake env lean .github/tests/Integration/SourceInterfaceAssumptions.lean` after
building its imports. The expected transitive dependencies are:
[Audit source](../.github/tests/Integration/SourceInterfaceAssumptions.lean)

| Declarations | Lean axioms |
| --- | --- |
| `Detachment.Derived.sound`, `Detachment.Safe.mp`, `Membership.Bijection.inverse`, `Cantorian.SingletonGraph.value` | None |
| `Postfix.run_frame`, `Postfix.run_map` | `propext` |
| `NF.stratifiedAt_rename` | `Quot.sound` |
| `Search.ProofCommands.compile`, `.hit_sound`, `.compiled_detects` | `propext`, `Quot.sound` |
| `NF.comprehension_closed`, `NF.setModel_iff_assignmentValid`, `NF.SetModel.inverseGraph_exists`, `NF.SetModel.cantorian_of_reverseBijection`, `NF.SetModel.stronglyCantorian_implies_cantorian` | `propext`, `Quot.sound` |
| `BinaryImplication.holds_mp`, `Terminal.PackedAgreement.steps`, `.replay`, `.prefix_not_halted`, `Cantorian.eval_axiomSentence`, `Cantorian.assignmentValid_withAxiom_iff`, `NF.csModel_iff_assignmentValid` | `propext`, `Classical.choice`, `Quot.sound` |
| `NF.SetModel.finiteCardinal_exists`, `.finite_subset`, `.natural_disjoint`, `.powerset_not_injects_singletons`, `.singletons_powerset_exchange`, `.universal_not_finite`, `.extensionalChart_exists` | `propext`, `Classical.choice`, `Quot.sound` |
| `NF.SetModel.naturalSystem_exists`, `NF.NaturalSystem.iteration_oneStep`, `.recurse_defined`, `.operationLaws`, `.paModel` | `propext`, `Classical.choice`, `Quot.sound` |
| `NFU.FunctionModel.doubleSingleton_function_bound`, `NFU.SetModel.doubleSingleton_power_bound`, `.terminal_tower_of_not_infinity`, `NFU.applicative_infinity`, `NFU.applicative_cantorian` | `propext`, `Classical.choice`, `Quot.sound` |
| `NF.SingletonGraphs.cycle_strongCantorian`, `NFU.SetModel.periodic_function_defined`, `.graph_stable_fixed`, `.graph_extend_root`, `.graphNaturals_exists` | `propext`, `Classical.choice`, `Quot.sound` |
| `NFU.SetModel.graph_glue_stable`, `.stableFixed_iff_fixedMembers`, `.fixedInfinity_of_adjunctionInfinity`, `.fixed_inductive_of_adjunctionInfinity` | `propext`, `Classical.choice`, `Quot.sound` |
| `NFU.SetModel.graph_class_representation_of_definable`, `.tupleTrace_class_representation_core`, `.fixedRelation_code_exists_core`, `.fixedRelationOfCode_surjective_core`, `.forall_fixedRelation_iff_core`, `.exists_fixedRelation_iff_core` | `propext`, `Classical.choice`, `Quot.sound` |
| `NFU.SetModel.graphRank_initial`, `.graph_projection`, `.fixed_formula_trace`, `.fixed_replacement`, `.fixed_zf` | `propext`, `Classical.choice`, `Quot.sound` |
| `NFU.SetModel.fixed_class_comprehension`, `.fixedSquareContext` | `propext`, `Classical.choice`, `Quot.sound` |
| `NFU.SetModel.coherent_recurrent_pattern`, `.coherent_recurrent_class` | `propext`, `Classical.choice`, `Quot.sound` |
| `SquareContext.recurrent_patterns_on_family` | `propext`, `Classical.choice`, `Quot.sound` |

The [NFU Infinity construction](Theory/NFU/Infinity.lean) requires only a
Boolean applicative context at its final entry point. The core NFU model has
no Infinity or CS field. Every finite-family induction, cardinal injection,
and function-model bound used by the proof is constructed internally.
The separate [CS theorem](Theory/NFU/ApplicativeCantorian.lean) requires its
explicit readback hypotheses. These distinctions are enforced by the
[NFU consumer](../.github/tests/Theory/NFUInfinity.lean).

The [fixed inductive set](Theory/NFU/FixedInfinity.lean) needs the inhabited
core NFU model and adjunction Infinity, not CS. Setwise stability of the
represented collection fixes the glued root. Zero and successors of fixed
elements are fixed separately. Pointwise fixedness of every element is
a stronger conclusion and is not used here.
[Independent consumer and audit](../.github/tests/Theory/NFUFixedInfinity.lean)

The [fixed graph-type interpretation](Theory/NFU/FixedZF.lean) proves the
existing ordinary `Theory.ZF.Model` predicate from core NFU, full CS, and the
exact adjunction-Infinity sentence. It constructs all pure schema witnesses
and uses the inductive set above. [Rank projection](Theory/NFU/CantorianRanks.lean)
uses internal well-foundedness only on represented sets. The fixed domain is
an external subtype; no stratified definition of the entire fixed class is
assumed. The [partial Replacement proof](Theory/NFU/FixedSchemas.lean)
constructs its represented domain and least-rank outputs, so it needs neither
totality nor uniqueness outside the fixed domain. These interpretation
theorems do not assert external well-foundedness or object-model Choice.
[Consumer](../.github/tests/Theory/NFUFixedZF.lean)

The [class comprehension theorem](Theory/NFU/ClassComprehension.lean) constructs
a coherent raw graph representative for each first-order predicate over fixed
sets with represented class parameters. It uses CS for fixed-domain
projection when interpreting quantifiers. Given an ambient stratified
predicate or tuple trace, [direct gluing](Theory/NFU/GraphCollections.lean)
already gives the raw representative in core NFU, without rank overspill
or an external comprehension assumption. Quantifiers in these formulas
range over sets. The class representative may be nonfixed. The associated
`fixedSquareContext` reuses the generic square interface and supports schemas
with these class parameters. Neither Infinity nor the ZF assembly is imported
by this class component. [Consumer](../.github/tests/Theory/NFUClasses.lean)

The [coherent recurrence construction](Theory/NFU/RecurrentPatterns.lean)
derives one trace class recurring on every fixed test set above every internal
ordinal bound. The [generic set-indexed argument](SetTheory/Classes/RecurrentPatternBounds.lean)
uses actual Separation and Replacement in the square context, including its
class parameters; it does not assume the desired bounds or select a sequence
indexed by all ordinals. The NFU proof then uses its represented good-pattern
condition and the proved graph-rank overspill theorem. Its import boundary
still excludes the optional Infinity and ZF assemblies.
[Consumer](../.github/tests/Theory/NFURecurrentPatterns.lean)

### Ordinal partitions and preparation

`Classes.Partition` proves the zero and successor cases using internal
order-isomorphism graphs for samples, class comprehension, and coherent
recurrence. `partition_succ` accepts an arbitrary internal size ordinal;
`partition_numeral` is external finite iteration. Neither theorem applies
object-model induction to a predicate quantifying over all represented
classes. The corresponding NFU instances derive the two class capabilities
from core NFU and full CS.
[Partition](SetTheory/Classes/Partition.lean) ·
[NFU instance](Theory/NFU/Partition.lean) ·
[Exact audit](../.github/tests/Integration/ClassPartitionAssumptions.lean)

`Classes.HostedSampleBounds` requires a class containing ordinals and closed
under Pairing and Union, plus internal omega and an unbounded ordinal class.
It constructs host-contained finite samples and their host-contained graph
witnesses for every internal natural. Replacement collects their least
bounds into a single ordinal. `Classes.Preparation` adds a host order with
actual internal ordinal graphs for its predecessor sets, a successor
partition property, and a set bound for each section of the admitted
relation. The two-stage proof and least failing-pair argument then produce
one ordinal working for every pair of host function graphs. These neutral
modules import no NF, NFU, or Cantorian theory.
[Common bounds](SetTheory/Classes/HostedSampleBounds.lean) ·
[Class order](SetTheory/Classes/ClassWellOrder.lean) ·
[Uniform preparation](SetTheory/Classes/Preparation.lean) ·
[Import-boundary consumer](../.github/tests/SetTheory/ClassPreparation.lean)

`Classes.ConstructiblePreparation` constructs both host capabilities from
ambient ZF and the existing relative-constructible hierarchy. It transfers
actual predecessor collapse graphs from the host before taking minima with
ambient class parameters. `NFU.Preparation` supplies that ambient ZF model
from core NFU, adjunction Infinity, and full CS; it retains the successor
partition hypothesis explicitly. No condensation, tower, or finite
valuation theorem is included in this contract.
[Constructed host](SetTheory/Classes/ConstructiblePreparation.lean) ·
[NFU instance](Theory/NFU/Preparation.lean)

The exact audit records `propext` and `Quot.sound` for
`OrderTypeWitness.wellOrder`. The audited common-bound, class-selection,
two-stage, uniform-preparation, transitive-class collapse, actual
constructible-host, and NFU preparation declarations each use exactly
`propext`, `Classical.choice`, and `Quot.sound`. These are Lean dependencies;
the object-model hypotheses remain the explicit arguments above.
[Exact audit](../.github/tests/Integration/ClassPreparationAssumptions.lean)

These Lean dependencies are separate from the explicit model, row-validity,
and table-agreement hypotheses described below. In particular, a conditional
model theorem does not assert that its model exists.

### NFU source syntax and raw class codes

The NFU source theory has an explicit set predicate, membership-implies-sethood,
set-guarded extensionality, and all parameterized stratified comprehension
instances. `Foundation.Theory.models_theory_iff` proves its exact agreement
with `NFU.SetModel`; Foundation supplies ordinary logical equality.
Infinity and full CS are independent optional sentence extensions. The
combined model theorem states exactly core NFU, adjunction-family Infinity,
and full CS. Ordinary completeness produces ordinary source proofs; it does
not supply an internal proof-code transformation or a uniform satisfaction
predicate.
[Core axioms](Theory/NFU/Axioms.lean) ·
[Proof backend](Theory/NFU/Foundation/Theory.lean) ·
[Optional composition](Theory/NFU/Foundation/InfinityCS.lean)

The independent pure and extended source consumers check the exact axiom set
`propext`, `Classical.choice`, and `Quot.sound` for their completeness roots.
The pure consumer also rejects imports of the Cantorian component and the NFU
Infinity construction. The raw-class-code consumer checks that same exact
three-axiom set for `fixedRelation_code_exists_core`.
[Core raw codes](Theory/NFU/RawRelationCodes.lean)
give a surjective reading of ambient objects as the already admitted
represented binary classes. Neither CS nor Infinity is a premise of
`fixedRelation_code_exists_core` or the resulting quantifier equivalences.
[Independent core consumer and audit](../.github/tests/Theory/NFURawRelationCodes.lean) ·
[Pure proof consumer](../.github/tests/Theory/NFUProofTheory.lean) ·
[Extended proof consumer](../.github/tests/Theory/NFUProofExtensions.lean)

### Internally coded satisfaction and isomorphisms

`Classes.satisfaction_of_graph_isomorphism` transports coded satisfaction
through an actual internal function graph that is onto the target and reflects
both equality and membership. Formula words, parse indices, and tuple lengths
range over the model, including nonstandard values. The proof uses internal
ordinal induction on formula nodes and proves the reverse existential step
from surjectivity. Its independent consumer verifies exactly `propext`,
`Classical.choice`, and `Quot.sound`, with ambient ZF stated explicitly and no
NF, NFU, or constructible-order import.
[Isomorphism theorem](SetTheory/Classes/FoundationIsomorphism.lean) ·
[Consumer and exact audit](../.github/tests/SetTheory/CodedIsomorphism.lean)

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
axiom-form constant after its proof body is erased. Its proof by cases on the first
transition needs **no Lean axioms**, as does `advance_join`. The native register
theorems `Macros.clear` and `Macros.Walk.halts_iff` now need only `propext`,
as do `PartialRun.advance_freeze`, `SegmentSimulation.of_prefix` and
`halts_bypass_iff`. The [exact native audit](../.github/tests/Integration/NativeMacroAssumptions.lean)
checks these dependencies. The audit uses `collectAxioms` and the serialized
dependency extension rather than counting axiom-form exports as new assumptions. [Theorem source](Machine/PartialRun.lean) ·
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

The ordinary finite interfaces in [`Calculus.Detachment`](Calculus/Detachment.lean)
and [`Search.ProofCommands`](Search/ProofCommands.lean) assume no arithmetic or
set theory. `Derived.sound` takes validity of the basis and closure under modus
ponens. Administrative `Safe` headers become usable in detachment only after
the caller proves constructor injectivity, disjointness from the selected
atomic class, and the atomic-antecedent property of proved implications.
Being stored safely is not itself a derivation of the stored header.

`ProofCommands.compile` takes a retained-row family with a fixed rank-zero
length and an injective, nonzero implication constructor. It compiles an
ordinary finite derivation into an ordinary finite command list above arbitrary
incoming data. `compiled_detects` observes a cache value immediately before a
pop. Conversely, `hit_sound` requires a supplied invariant holding at zero and
all rows at positive cache values, and preserved by headers and detachment.
These obligations are explicit theorem arguments. No link to a register
program, physical tape, fair enumeration, or nonstandard coded derivation is
part of these statements. [Compiler consumer](../.github/tests/Search/ProofCommands.lean)

[`BinaryImplication.Holds`](Calculus/BinaryImplication.lean) recursively
interprets the shared even/odd Cantor coding with an additional numerical
guard: at `imp a b`, its reading is `1 < b ∧ (Holds relation a → Holds relation b)`.
Its exclusion of
codes one and three therefore follows from the guard for every supplied
relation. It is not a proof of consistency of a row system or a set theory.
An application must prove its own row validity and any relation facts used
to exclude a different code. [Guard consumer](../.github/tests/Calculus/BinaryImplication.lean)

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

### Pure NF and full Cantorian sets

[`Logic.Stratification`](Logic/Stratification.lean) is a syntactic
predicate on the existing membership formulas. Equality preserves integer
type labels, membership raises the label by one, and each binder selects its
own label. Bound variables continue to quantify over the entire carrier.
Renaming and substitution theorems record the corresponding type conditions.
They assume no membership structure or model existence.

[`NF.SetAxiom`](Theory/NF/Axioms.lean) consists of extensionality and universal
closures of stratified-comprehension instances with scope checks. `NF.Axiom`
adds the four ordinary logical equality sentences used by the shared
natural-deduction calculus. The latter hold under ordinary equality for any
membership relation and are separate from the set-existence axioms.

`NF.SetModel E` supplies a nonempty carrier, extensionality, and comprehension
for those stratified membership formulas. `setModel_iff_assignmentValid`
proves equivalence with the displayed axiom predicate. Universal sets, empty
sets, pairs, and ordered pairs are constructed from the supplied model. The
axiom and semantic modules import no Cantorian component, ZF schema,
Foundation model, or object-theory Choice principle.
[Model interface](Theory/NF/Semantics.lean) ·
[NF-only consumer](../.github/tests/Theory/NF.lean)

The independent [`SetTheory.Cantorian`](SetTheory/Cantorian/README.md)
component defines `IsCantorian` through a singleton image and a set-coded
bijection, and `IsStronglyCantorian` through the singleton map's set graph.
An external bijection is insufficient. Its full-CS sentence `axiomSentence`
says every Cantorian set is strongly Cantorian, with no well-orderability
restriction. `eval_axiomSentence` proves the exact reading. `withAxiom base`
adjoins it to any membership theory, and
`assignmentValid_withAxiom_iff` decomposes its models over a nonempty carrier.
The component imports neither NF nor ZF.
[Definitions](SetTheory/Cantorian/Basic.lean) ·
[Sentence](SetTheory/Cantorian/Sentence.lean) ·
[Generic extension](SetTheory/Cantorian/Extension.lean) ·
[Definition source](https://randall-holmes.github.io/Papers/foundations3.pdf),
printed pages 27 and 32.

`NF.SetModel.inverseGraph_exists` constructs the inverse of a set graph by
stratified comprehension. `singletonImage_exists` similarly constructs a
singleton image. These enable `stronglyCantorian_implies_cantorian` and
`cantorian_of_reverseBijection` under pure NF. No CS sentence or additional
model field enters either theorem.
[Inverse graph construction](Theory/NF/Graphs.lean) ·
[Pure-NF Cantorian client](Theory/NF/Cantorian.lean) ·
[Import-boundary consumer](../.github/tests/Theory/NFSingletons.lean)

The pure-NF finite-cardinal development constructs zero, successor classes,
and their least internal closure. Its induction principles apply to internal
sets or to predicates accompanied by actual stratified formulas. This
distinction is retained in finite-subset closure, injection comparison, and
finite-family maxima. It does not identify internal finiteness with external
finiteness. [Construction](Theory/NF/FiniteCardinal.lean) ·
[Comparison](Theory/NF/FiniteCardinal/Comparison.lean)

`SetModel.universal_not_finite` derives Infinity from the same pure-NF model
fields. Its three-tag descent uses actual set-coded cardinal maps and three
least internal sets. Both induction predicates carry explicit definability
witnesses. `SetModel.extensionalChart_exists` then derives the homogeneous
pair and the typed extensional chart from the resulting internal universe
injection. Neither theorem takes Infinity, a chart, CS, or an arithmetic
interpretation as an additional hypothesis. The chart represents internal
total function graphs, not arbitrary external functions.
[Infinity](Theory/NF/Infinity.lean) ·
[Chart](Theory/NF/FiniteCardinal/Chart.lean) ·
[Import-boundary consumer](../.github/tests/Theory/NFInfinity.lean)

`SetModel.naturalSystem_exists` constructs a homogeneous Peano domain from
the same finite-cardinal objects. The generic iteration relation quantifies
over internal graphs. Its inversion, totality, uniqueness, and extracted
function equations are proved using explicit stratified predicates.
Addition and multiplication instantiate this recursion and satisfy the
shared six operation laws on the natural subtype. Structural translation of
every named PA formula into a stratified guarded membership predicate
establishes `NaturalSystem.paModel`; applying it to the constructed domain
requires only `SetModel E`. This does not assert correctness of any separate
machine or proof compiler on internal proof codes.
[Recursion](Theory/NF/PrimitiveRecursion.lean) ·
[Arithmetic laws](Theory/NF/Arithmetic.lean) ·
[Full formula induction](Theory/NF/PAInduction.lean) ·
[PA consumer](../.github/tests/Theory/NFPA.lean)

`NF.arithmeticSentence` supplies a fixed, closed membership formula for each
bounded arithmetic sentence. Its zero, natural domain, and operation graphs
are explicit finite-cardinal definitions. `arithmeticSentence_eval` and
`SetModel.canonicalNaturals_paModel` prove the exact reading and full PA from
the pure NF model fields. The separate `NF.SigmaOneSound T` hypothesis says
that every sentence certified by the positive syntactic `IsSigmaOne` grammar
whose displayed translation is derivable in `T` is true in the standard
natural numbers. That grammar is a sufficient Σ₁ criterion, not a normalizer.
The soundness hypothesis implies consistency;
no soundness hypothesis is required to construct or verify the translation.
The generic template-correctness theorem uses exactly `propext` and
`Quot.sound`. The canonical NF reading and the soundness consequences use
exactly `propext`, `Classical.choice`, and `Quot.sound`.
[Reading](Theory/NF/ArithmeticReading.lean) ·
[Soundness definition](Theory/NF/ArithmeticSoundness.lean) ·
[Exact audit](../.github/tests/Integration/NFArithmeticReadingAssumptions.lean)

Only the optional [`NF.CantorianSets`](Theory/NF/CantorianSets.lean) module
selects `withCS` and `CSModel`. `csModel_iff_assignmentValid` identifies that
model interface with a nonempty model of the displayed extension.
`CSModel.cantorian_iff_stronglyCantorian` uses the additional CS field for one
direction and the pure-NF construction for the other. These are semantic
consequences, not supplied natural-deduction derivations of the corresponding
sentences. `nf_consistent_of_withCS` transfers consistency downward, not
unprovability upward. Model existence, effective arithmetic interpretation,
internal proof compilation, and independence require separate proofs.
[Optional-composition consumer](../.github/tests/Theory/NFCS.lean) ·
[Module guide](Theory/NF/README.md)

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

[`Terminal.PackedAgreement`](Machine/Binary/Terminal/Packed.lean) is a checked
table correspondence, with equal working-state counts and exact agreement on
each row's destination, write, and movement. Its step and replay theorems
retain the final write and move before entering the terminal code. The packed
partial runner then stops; the native terminal runner and `totalPackedStep`
stutter. `prefix_not_halted` requires a successful finite packed replay to
a live endpoint and proves only the corresponding finite nonhalting prefix.
The projection records relative tape contents and drops the absolute head
coordinate. These execution theorems assume no object theory and establish
no unbounded nonhalting claim. [Final-action and time consumer](../.github/tests/Machine/TerminalPacked.lean)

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

`Classes.ConstructibleEnumeration` constructs internally represented
ordinal covers of every constructible stage and derives the object-model
Choice axiom in `ConstructiblePoint ∅` from ambient ZF alone. Its recursion
uses model ordinals and represented histories. It does not assume external
well-foundedness of the source membership relation. The generic
`Choice.EnumeratedHierarchy` interface then gives a definable order by first
appearance and least enumeration position. This order respects membership,
has minima on every nonempty internally definable class, and has internally
represented predecessor segments. `Classes.ConstructibleUniverse` proves
that every member of this host is internally constructible, using the
existing transitive-class stage-absoluteness theorem. The selected hierarchy
retains its proved stage equation, which bounds the canonical order's
predecessor segments by actual constructible levels.
[Stage covers and Choice](SetTheory/Classes/ConstructibleEnumeration.lean) ·
[Global order](SetTheory/Classes/ConstructibleOrder.lean) ·
[Internal constructibility](SetTheory/Classes/ConstructibleUniverse.lean) ·
[Independent consumer and exact axiom audit](../.github/tests/SetTheory/ConstructibleOrder.lean)

The audited declarations `constructible_enumerated_hierarchy`,
`constructible_choice`, `constructible_zfc`, `constructibleGlobalWellOrder`,
and `constructible_universe` each use exactly `propext`, `Classical.choice`,
and `Quot.sound` as Lean axioms. The displayed ambient ZF hypothesis remains
an explicit argument of each construction; Lean's `Classical.choice` is not
used as an unproved object-model Choice principle.

`Order.InfiniteSquare.infinite_ordinal_square` constructs internal injections
in both directions between every infinite model ordinal and its square,
under ZF alone. Its proof orders pairs by their largest coordinate and uses
internal transfinite induction, with finite pigeonhole bounds proved by
internal natural-number induction. `Order.SuccessorCardinal` obtains the
successor from the existing Hartogs construction. With a definable global
order, it constructs the injection graphs for unions and proves that every
represented function from a domain of predecessor cardinality into that
successor has a bounded range. `Classes.ConstructibleCardinality` uses the
actual normalized formula descriptors and finite tuple graphs to prove the
constructible-stage cardinal bound. These results do not use external
well-foundedness, external cardinal arithmetic, or an assumed condensation
principle. The initial segments of the global order also have actual
internally represented order-type graphs, via `segment_collapse`.
[Infinite squares](SetTheory/Order/InfiniteSquare.lean) ·
[Successor range bounds](SetTheory/Order/SuccessorCardinal.lean) ·
[Constructible stage bounds](SetTheory/Classes/ConstructibleCardinality.lean) ·
[Consumer and exact axiom audit](../.github/tests/SetTheory/InternalCardinals.lean)

`Classes.Coded.Condensation` proves the small-hull condensation theorem
internally. Its hull is obtained by omega iteration of a finite catalogue
of actual definable witness queries. The catalogue includes stage
appearance, bounded appearance, normalized descriptions, parameter tuples,
and set satisfaction witnesses. It is not an assumed expanded elementary
submodel. Internal node induction proves coded elementarity, and the
Mostowski graph preserves all internally coded formulas, including words
that may be nonstandard externally. The proof then derives the exact
Def-image equation and the stage-image equation by internal ordinal
induction. A represented image of the hull's ordinals gives the collapse
height. No external well-foundedness or standard-only truth argument is
used.
[Finite witness hulls](SetTheory/Recursion/FiniteWitnessHull.lean) ·
[Actual query catalogue](SetTheory/Classes/Coded/CondensationQueries.lean) ·
[Def-image equation](SetTheory/Classes/Coded/CondensationDefImage.lean) ·
[Stage-image induction](SetTheory/Classes/Coded/CondensationStages.lean) ·
[Condensation](SetTheory/Classes/Coded/Condensation.lean)

`Classes.ConstructibleHereditary` uses this actual collapse to prove that
membership in the constructible level at the successor of an infinite
ordinal bound is equivalent to the transitive closure of the singleton
having cardinality at most that bound. This gives subset closure.
`Classes.ConstructibleRangeBounds` selects represented appearance ordinals
and applies the proved successor range bound. The retained hierarchy stage
equation gives predecessor-segment closure. Together these prove all five
fields of `Order.ClosedPool` for the actual constructible host. Its range
clause quantifies over internal function graphs. `ClosedPoolOperations`
derives closure under internally finite subsets and ordinary set operations.
[Hereditary bounds](SetTheory/Classes/ConstructibleHereditary.lean) ·
[Range bounds](SetTheory/Classes/ConstructibleRangeBounds.lean) ·
[Actual closed pools](SetTheory/Classes/ConstructibleClosedPools.lean) ·
[Reusable closed-pool operations](SetTheory/Order/ClosedPoolOperations.lean)

`Classes.ConstructibleLadder` constructs closed levels for every internal
ordinal of that host. A represented transfinite history bounds the current
index and all previous cardinal heights; two Hartogs successors give the
next height. This choice satisfies the required index and earlier-level
membership clauses and is independent of a terminal tower height.
`ClosedLadder.initialGraph` represents each prefix, and `prefix_agrees`
proves equality after restriction. This supplies a closed-pool ladder; it
does not by itself construct the supported permutation tower or the finite
satisfaction interpretation.
[Canonical internal ladder](SetTheory/Classes/ConstructibleLadder.lean) ·
[Prefix graphs and coherence](SetTheory/Order/ClosedLadders.lean) ·
[Independent host consumer and axiom audit](../.github/tests/SetTheory/ConstructibleOrder.lean)

## Actual pool automorphisms

`SetTheory.Supported` supplies explicit pool codes, internally finite paths,
token tuples, descriptor coordinates, and fixed source formulas for their
relations. `tokenClosure_exists` derives the least internally finite closed
token set. Marked-path and smaller-pool preservation are proved from the
actual coordinate relation.

`partialIso_extension` derives extension of a represented closed partial
isomorphism inside a closed pool. Its atom and label witnesses realize the
transported positive and negative incidence sets; coloured labels use
proved coordinate recovery and reconstruction. The dependency induction
is first-order, and its finite iteration uses internally finite sets.

`automorphism_extension_exists` then constructs an actual total represented
automorphism by internal ordinal recursion. The predecessor history range
is pulled back to the host's actual predecessor segment before applying the
closed-pool range clause. This avoids assuming that the index ordinal or
history graph belongs to the pool. The resulting graph is a subset of the
pool and therefore belongs to any outer closed pool containing it.

These geometric theorems take the represented lower-code family as data.
The separate stage constructors below derive retained objects and the next
complete name/decoder pair from the earlier-stage invariants. The internal
ordinal tower is constructed and verified. Its finite-satisfaction client is
proved separately by `Evaluation.PreparedSatisfaction`, as described below.
[Component and scope](SetTheory/Supported/README.md) ·
[Actual partial-map extension](SetTheory/Supported/Extension.lean) ·
[Internal back-and-forth](SetTheory/Supported/BackAndForth.lean) ·
[Represented automorphisms](SetTheory/Supported/Automorphisms.lean) ·
[Independent consumer and exact axiom audit](../.github/tests/SetTheory/SupportedPool.lean)

The stronger finite geometry is now derived in
`SetTheory/Supported/FreshCopies.lean`, `SupportCopies.lean`, and
`SupportAmalgam.lean`. These construct actual fresh automorphisms and their
compatible finite amalgams. `supports_inter` proves intersection of closed
internally finite supports for any subgroup predicate. `fixed_tokens_iff`
identifies pointwise fixed tokens with coordinate closure, and
`least_support_exists` constructs least supports when the fixed-object
predicate is first-order definable. The group algebra is neutral in
`SetTheory/Actions`; the least-intersection proof is generic in
`SetTheory/Hulls/FiniteIntersection.lean` and uses internal finite iteration.
No arbitrary-intersection principle for stabilizers is assumed.

The represented derivatives and their internally finite iterations are
proved in `Supported/Derivatives.lean` and `DerivativeChains.lean`.
`small_pool_conjugation` constructs the smaller-pool image from the actual
earlier-code bounds. `raw_decoding` constructs the raw decoder itself.
The labelled alternate extension is an actual separated and replaced set;
its injectivity and multiplicity give the functional `Supported.Inverse`
relation. `Inverse.literalDescent` proves the strict label decrease from
actual coordinate closure and nested slot codes, using the earlier decoder
equivariance invariant. `InverseTermination` applies the generic internal
finite-chain construction, and `Retained` selects only objects with an
actual terminating even chain. Proper-level extensionality and full
symmetric comprehension, preserving the original support, are proved in
`RetainedExtensionality` and `SymmetricComprehension`.

`StageActionFamilies` constructs the actual represented graph actions;
`InducedActions` derives the next lower action family by derivative lookup.
`PatternInjectivity` proves small-pattern injectivity on a common finite
support. `Names`, `NamedDecoder`, and `NamedSurjectivity` construct a total
surjective orbit decoder, including its equivariance and tuple supports.
`StageDecoderBounds.stage_objects_in_outer` derives the proper-stage type
bound from this actual decoder and the closed-pool range clause. These are
stage-induction steps with explicit earlier-stage hypotheses. `UniformPreobjects`
and `UniformNames` prove joint definability in an internal history. `StageRecursion`
constructs the actual four-component histories, and `StageRecursionPrefixes`
proves their earlier equations remain valid in each longer history.
`TowerVerification.closedLadder_verified` discharges the ordinary invariant by
internal definable ordinal induction. `Tower` then derives extensionality and
symmetric comprehension for the actual constructed stages. This layer assumes
only the existing ZF host and a closed ladder, not a tower or finite-bank premise.
The fixed-formula singleton-lowering adapters and internally finite common
frame constructions are exposed separately. These interfaces do not assume
the finite-satisfaction endpoint that their later client constructs.
[Derivative consumer](../.github/tests/SetTheory/SupportedDerivatives.lean) ·
[Preobject consumer](../.github/tests/SetTheory/SupportedPreobjects.lean) ·
[Tower consumer and exact axiom audit](../.github/tests/SetTheory/SupportedTower.lean)

`Actions.finite_support_union` assumes an internally finite represented
parameter set, a definable two-argument predicate, and the existence of a
finite support for each parameter. Internal finite-set induction constructs
a common finite support in the same host. It has no selected-support-function
premise and no object-theory choice hypothesis beyond ZF.
[Finite common supports](SetTheory/Actions/FiniteSupports.lean)

`Tower.chain_group_action`, `chain_support_exists`, `chain_least_support_exists`,
and `chain_actions_agree` use an actual represented `LevelChain`, with its
internally finite length and endpoint inside the constructed tower. The
least-support argument applies the existing subgroup intersection theorem to
the proved chain action. `mixed_chain_least_support_exists` additionally takes
definable chain, length and object functions indexed by a represented
internally finite parameter set, and constructs one least closed common frame.
The host's ZF axioms, definable well-order and closed ladder remain explicit.
[Chain actions](SetTheory/Supported/TowerChainSupports.lean) ·
[Mixed frames](SetTheory/Supported/TowerMixedSupports.lean)

`selectFamilySupport` uses the supplied definable global well-order to select
a least common frame, with an explicit fallback when no such frame exists.
Its specification requires existence of a least common frame and is proved
from that premise. `Tower.mixedFrame_spec` discharges that existence premise
for the represented internally finite tower families described above, using
`mixed_chain_least_support_exists`. `mixedFrame_defined` proves uniform
first-order definability in the height and represented parameter-set
arguments, with the definable chain and object getter functions fixed.
[Generic selection](SetTheory/Supported/FiniteSupportSelection.lean) ·
[Actual tower specialization](SetTheory/Supported/TowerFrameSelection.lean)

`marked_support_rigidity` requires a genuine group action, setwise support of
the member family, marked supports of its members, and an unmarked support of
the selected member. Fresh-copy construction and support intersection remove
the marked part. This is the marker-elimination implication, not an assertion
that the finite-bank selectors or their marked supports have been constructed.
[Rigidity implication](SetTheory/Supported/MarkedRigidity.lean) ·
[Typed consumer and axiom audit](../.github/tests/SetTheory/SupportedTypedTower.lean)

`Tower.singleton_chain_marked_support` constructs the marked support of an
actual singleton after an internally finite derivative chain. Its hypotheses
give a represented `LevelChain`, a bounded endpoint above a proper lower
level, and a typed lower object. `liftChainSupport_marked` and the existing
token-closure lemma preserve the endpoint marker while raising and closing
that support. This does not assert an unmarked support for an arbitrary
selector output.
[Chain markers](SetTheory/Supported/DerivativeChainMarkers.lean) ·
[Singleton chain supports](SetTheory/Supported/TowerChainSingletons.lean)

`Tower.TypedOperations` works in the same ZF host, definable global well-order,
and actual closed ladder. The levels satisfy `upper ∈ succ top`, `lower ≠ 0`,
and `lower ∈ upper`. Typed comprehension proves the extension witnesses for
unordered pairs, intersection, and relative complement. `extensionChoice`
uses the supplied order to select an object inside the actual upper domain;
on invalid requests its domain-membership result uses nonemptiness, not an
assertion of the requested extension. Definability of these three operations
is proved in their object arguments with the two levels fixed.
[Concrete operations](SetTheory/Supported/TypedOperations.lean) ·
[Selection specification](SetTheory/Supported/TypedOperationSelection.lean)

`singleton_action_value`, `unordered_action_value`,
`intersection_action_value`, and `complement_action_value` take an actual
upper-level automorphism and typed operands. Singleton and unordered-pair
operands are at the lower level and use the derivative of that automorphism;
intersection and complement operands are at the upper level. The equalities
are proved from membership transport and extensionality. They have no
invariance premise for the selecting order and no hypothetical selector
equivariance field. The graph and algebraic laws use these actual operations.
[Action compatibility](SetTheory/Supported/TypedOperationActions.lean) ·
[Consumer and exact axiom audit](../.github/tests/SetTheory/SupportedTypedOperations.lean)

`PositionedEvaluation.eval_relates` uses definable position and value
relations between two recursive algebras. Its hypotheses give domain bounds,
agreement of readiness tests, related defaults and child positions, and
preservation by the selection operation. Definable ordinal induction proves
the relation for the represented evaluation at every internal ordinal code;
external well-foundedness is not assumed. `eval_commutes` is the functional
specialization.
[Evaluation transport](SetTheory/Recursion/PositionedEvaluationTransport.lean) ·
[Consumer and axiom audit](../.github/tests/SetTheory/PositionedEvaluationTransport.lean)

`NF.FiniteAxioms.Numerical.eval_congr_on_atoms` needs only the ordered-ring
signature structure and quantifier-free syntax, without PA or set-theory
axioms. `FiniteSatisfaction.Satisfied.restrict` and `exists_bounded_iff` operate
in an arbitrary ZF host. They restrict or normalize an existing bounded truth
witness. The explicit empty-cutoff witness does not establish the positive
cutoff cases and does not discharge the NFU source-bank sentence.
[Truth restriction](Theory/NF/FiniteAxioms/FiniteSatisfaction/Restriction.lean) ·
[Consumer and axiom audit](../.github/tests/Theory/NFFiniteSatisfaction.lean)

`Tower.TypedRelations.formulaObject_spec` and its concrete constructors use
the same ZF host, definable global well-order, closed ladder, and proper
finite slice. Their witnesses are constructed by typed comprehension or
bounded definable selection. The ordered-pair action theorem is proved from
the actual singleton and unordered-pair actions. It does not assume that
the selecting order commutes with automorphisms. The public relation
consumer permits only `propext`, `Classical.choice`, and `Quot.sound` and
requires the audited declarations to exist.
[Typed comprehension](SetTheory/Supported/TypedRelationsComprehension.lean) ·
[Concrete witnesses](SetTheory/Supported/TypedRelationsWitnessOperations.lean) ·
[Relation consumer](../.github/tests/SetTheory/SupportedTypedRelations.lean)

`Evaluation.SupportedWindow.Window.satisfied` proves bounded satisfaction
of the actual forty-clause list. Its explicit premises are the valid
six-center window, common bounded atom truth on that window, bounded
flag-conditioned member supports, and flag-conditioned named-index
agreement. The twenty-two core clauses and fifteen local Cantorian clauses
need only the window and common truth. Every assignment ranges over the
full internal omega. The consumer checks exact equality with the standard
three-axiom set for the final theorem and each of its three clause-family
endpoints; this kernel audit is separate from proving the displayed
geometric premises in a source model. The following prepared construction
discharges those premises.
[All-clause theorem](Theory/NF/FiniteAxioms/Evaluation/WindowSatisfaction.lean) ·
[Local-clause consumer](../.github/tests/Theory/NFSupportedLocalClauses.lean) ·
[All-clause consumer](../.github/tests/Theory/NFSupportedWindowSatisfaction.lean)

### Constructed source finite bank

`Evaluation.MarkerColors.prepared_satisfaction` assumes the displayed actual
two-stage preparation in an ambient ZF model and a transitive inner ZF
class containing its ordinals and omega. The inner class carries a definable
global well-order and its closed ladder. Both coloring graphs and the
admission relation are the concrete graphs in the theorem's type. The
theorem constructs a represented truth set satisfying all forty clauses.
It does not take an evaluation, support, index-bound, or bounded-satisfaction
witness as an additional premise.
[Prepared satisfaction](Theory/NF/FiniteAxioms/Evaluation/PreparedSatisfaction.lean)

The preparation's first homogeneity yields the actual common atomic truth
and marker exclusions. The graph and member families are represented and
internally finite; their selected common frame is constructed. Marked
support descent, the proved exclusions, and support raising yield pointwise
supports for the mixed graph. The auxiliary hosted prefix construction and
canonical-domain propagation prove the exact admission bound. The second
homogeneity then identifies the named indices under their bounded true-flag
conditions. No selection-equivariance premise or external finiteness premise
is used.
[Support endpoint](Theory/NF/FiniteAxioms/Evaluation/PreparedRigidity.lean) ·
[Domain bound](Theory/NF/FiniteAxioms/Evaluation/PreparedPrefixBounds.lean) ·
[Index endpoint](Theory/NF/FiniteAxioms/Evaluation/PreparedNamedAlignment.lean) ·
[Geometry audit](../.github/tests/Theory/NFPreparedGeometry.lean)

`NFU.SetModel.fixed_finite_satisfaction` constructs that preparation in the
constructible class of the actual NFU fixed-point universe. Its object-theory
assumptions are core NFU, the separate adjunction Infinity capability, full
CS, and the displayed partition property at height `10 * cutoff + 16`.
Every cutoff is an arbitrary member of the fixed-point model's internal
omega. The proved omega correspondence and finite-satisfaction transport
return the witness to the fixed-point universe.
[NFU realization](Theory/NFU/FiniteEvaluationSatisfaction.lean) ·
[Actual preparation](Theory/NFU/FiniteEvaluationPreparation.lean)

`NFU.Foundation.FiniteBank.proves_bank` is an ordinary derivation
`withInfinityCS ⊢ FiniteSatisfaction.bankSentence`. Completeness is applied
to actual equality models of the displayed source theory. The bank sentence
is the conclusion, not an extra theory axiom or theorem argument. The final
source consumer directly checks this derivation, rejects machine imports,
and audits each of the four assembly endpoints for exactly `propext`,
`Classical.choice`, and `Quot.sound`.
[Source theorem](Theory/NFU/Foundation/FiniteBank.lean) ·
[Exact source audit](../.github/tests/Theory/NFUSourceFiniteBank.lean)


## Ordered PA views and internal epoch synchronization

`Arithmetic.Model.OrderedCarrier` gives a nominal ordered-semiring view of
an existing PA model. Addition, multiplication, order, and truncated
subtraction are its existing `addA`, `mulA`, `leA`, `ltA`, and `subA`.
The algebraic instances are proved from the displayed PA model hypothesis.
This view changes neither the original carrier's instance search nor the
model's induction schema. `definableInduction` requires an actual arithmetic
definability witness for its predicate.
[Ordered carrier](Arithmetic/Model/PA/OrderedCarrier.lean) ·
[Definable induction](Arithmetic/Model/PA/OrderedInduction.lean)

`OrderedCarrier.Cantor.double_tail_bound` and the diagonal-band theorem
use the existing model `pairC`, `fstC`, and `sndC`, without assuming that an
inverse coordinate is monotone. `Search.Arithmetic.CantorEpochs.synchronize_beta`
uses the client's residual bound and exhaustion law, the beta sequence's
initial value and recurrence below a displayed model bound, and a prefix
parameter at least three. It proves that the cursor at the precise coded
index equals that prefix code. Every index, length, and command word is a
model element. The proof performs arithmetic definable induction twice;
it does not replace internal lengths by external natural numbers.
[Internal Cantor bounds](Arithmetic/Model/PA/CantorBounds.lean) ·
[Exact internal synchronization](Search/Arithmetic/CantorEpochs.lean)

`FinitePropagation.backward` propagates an arithmetically definable binary
predicate backward along an arithmetically definable sequence of arbitrary
model-valued length. `backward_beta` supplies the existing beta-definability
witness. Neither theorem assumes induction for arbitrary external
properties. The independent consumer audits definable induction, the
Cantor tail bound, both synchronization interfaces, and beta backward
propagation. Each audited root uses exactly `propext`, `Classical.choice`,
and `Quot.sound`.
[Finite backward propagation](Arithmetic/Model/FinitePropagation.lean) ·
[Consumer and exact axiom audit](../.github/tests/Arithmetic/ModelCantorEpochs.lean)

`IndexedIteration.exists_sequence` reuses beta-coded iteration on a pair
of index and value to construct a definable sequence for any arithmetically
definable index-dependent transition. This supplies
`CantorEpochs.cursor_exists` from residual definability, rather than asking
clients to postulate the existence of a cursor history. Both roots have the
same exact three-axiom audit in the model-epoch consumer. The underlying
`Iteration` interface is universe-polymorphic, as are `BetaTraces` and the
arithmetic definability interfaces it uses.
[Indexed iteration](Arithmetic/Model/IndexedIteration.lean)

## Arithmetic syntax bridges and the NF companion

`OrderedCarrier.foundation_paModel` interprets the existing bounded PA
model in Foundation's ordered-ring language. Every Foundation formula is
proved finitely definable on the original carrier before its induction
instance is derived. `NativePA.ofBoundedSentence_ordered` uses the existing
named-variable translator and an actual structure isomorphism to preserve
each closed bounded sentence. Both interfaces retain arbitrary nonstandard
model elements. Their independent consumer audits exactly `propext`,
`Classical.choice`, and `Quot.sound`.
[Foundation PA model](Arithmetic/Model/PA/Foundation.lean) ·
[Sentence bridge](Arithmetic/NativePA/BoundedSyntax.lean) ·
[Consumer](../.github/tests/Arithmetic/ModelFoundation.lean)

`Interpretation.TotalizedDirect` derives a total-domain arithmetic reading
from any direct arithmetic model reading. Retraction is specified by fixed
formulas: domain members represent themselves, and objects outside the
domain represent zero. Its projection is a semantic construction, never a
model-dependent formula. This is independent of NF, NFU, CS, and machines.
[Generic adapter](Arithmetic/Interpretation/TotalizedDirect.lean) ·
[Independent consumer](../.github/tests/Arithmetic/TotalizedDirect.lean)

`NF.ArithmeticInterpretation` constructs the direct arithmetic templates
from pure NF's uniquely specified finite-cardinal presentation, applies
that generic adapter, and reuses the existing effective companion and
proof-code transport. The PA base, preservation of consistency, template
facts, inhabited marker, and internal refutation translation are all
derived. A caller supplies the actual effective source theory extending
NF and, for the consistency conclusion, source consistency. The original
bounded arithmetic reading agrees with the companion reading for both
positive and negative sentences. The pure-NF consumer rejects CS and NFU
imports and checks the exact three logical axioms on every assembled root.
[Reading](Theory/NF/ArithmeticInterpretation/Reading.lean) ·
[Companion](Theory/NF/ArithmeticInterpretation/Companion.lean) ·
[Sentence and proof agreement](Theory/NF/ArithmeticInterpretation/BoundedSentences.lean) ·
[Consumer](../.github/tests/Theory/NFArithmeticInterpretation.lean)

The separate optional `ArithmeticInterpretation.Cantorian` module
specializes this construction to the finite NF+CS presentation. Its
`internal_refutation_to_finite` composes actual companion refutation
transport with the proved finite-source translation to the forty-clause
weak theory. This conclusion is not yet a translation from that weak
theory to a selected machine's numerical proof predicate.
[Optional composition](Theory/NF/ArithmeticInterpretation/Cantorian.lean) ·
[Consumer](../.github/tests/Theory/NFCSArithmeticCompanion.lean)

## Internal cut elimination, Herbrand extraction, and atomic replacement

`InternalProof.cut_elimination` normalizes actual coded sequent proofs in
arbitrary PA models. Its proved prerequisites include height-preserving
free substitution, conjunction and universal inversion, and cut-rank
reduction. `discharge_and_normalize` uses a client's actual finite, formed,
shift-closed axiom context and its coverage proof. Neither theorem assumes
the existence of a normalizer or standardness of the proof code.
[Projection inversion](FirstOrder/InternalProof/Projection.lean) preserves the
cut bound for either conjunct or any well-formed universal instance. The
principal universal case first selects a fresh parameter, then substitutes
the requested term. Inversion does not promise the same proof height.
[Cut elimination](FirstOrder/InternalProof/CutElimination.lean) ·
[Independent audit](../.github/tests/FirstOrder/InternalProof.lean)

`InternalHerbrand.normalize_and_extract` combines that result with a
definable induction on the normalized proof. It returns a coded finite
quantifier-free sequent, an actual proof of that sequent, and explicit
finite certificates for its existential instances. The typed quotation
bridge identifies every fixed universal quantifier-free source axiom with
the required prefix recognizer. These results pass an exact audit allowing
only `propext`, `Classical.choice`, and `Quot.sound`.
[Normalization and extraction](FirstOrder/InternalHerbrand/Normalization.lean) ·
[Instance certificates](FirstOrder/InternalHerbrand/Instances.lean) ·
[Independent audit](../.github/tests/FirstOrder/InternalHerbrand.lean)

`InternalPropositional.AtomAssignment.transport` performs actual proof
transport under an atomic replacement with an explicit arithmetic graph,
well-formedness proof, and shift-invariance proof. Quantifier-freeness and
cut-freeness exclude the inapplicable source rules; the replacement formulas
may themselves contain quantifiers. This construction is independent of NF,
NFU, ZF, Cantorian sets, and machines. Its independent audit allows exactly
the same three logical axioms.
[Atomic proof transport](FirstOrder/InternalPropositional/Proofs.lean) ·
[Independent audit](../.github/tests/FirstOrder/InternalPropositional.lean)

The literal WK22 and WK40 Herbrand endpoints use their actual finite axiom
recognizers and negative contexts. They make no consistency assertion. The
separate `FiniteBankTransfer.applicative_refutation` composes the finite stock,
the proved source bank, and the internal proof transports when a client
supplies `FiniteBank.proves_bank` as its bank derivation.
[Finite-theory endpoints](Theory/NF/FiniteAxioms/Herbrand.lean) ·
[Internal refutation transfer](Theory/NFU/Foundation/FiniteBankTransfer.lean)
