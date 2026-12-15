# OpenTuring proof library

[Install in a Lake project](#install-a-component-dependency) · [Choose an import](#choose-an-entry-point) · [External examples](../.github/ci/external/README.md)

Use the library to execute a machine, certify a decoder, relate a program to its implementation, or express a run inside a formal theory. Each of these has its own entry point. If you have a transition table and want to see a complete proof first, the [compiled walkthrough](../.github/tests/Machine/NewMachine.lean) gives a two-state machine, proves that it halts from blank tape, and shows the corresponding theorem for packed input.

The repository root is the Lake package. With Lean 4.36.0, build an individual import with
`lake build +OpenTuring.Machine.Binary.Transition`. Your own targets build their imports transitively.
The paths below are relative to this directory. The [assumption guide](Assumptions.md) explains
which model axioms a proof requires and how to audit its Lean axioms separately.

## Add a theory or a machine

OpenTuring has no default theory and no fixed roster of targets. Existing
machines and theories are regression clients, not cases that a new client
has to register with the library. Native execution and decoding can be used
without selecting a theory.

1. **Define the language and theory** in your own package. Reuse
   [axiom-set operations](Logic/AxiomSet.lean) to adjoin a closed sentence
   or combine predicates in a common language. For new symbols, state the
   syntax and semantic maps and whether induction and set schemas range over
   the old or expanded language.
2. **Supply a presentation if you search for proofs.** A set of axioms and
   an effective, checked presentation are different contracts. A result about
   standard codes is not an internal checker theorem. Keep the
   [presentation](Arithmetic/Presentation/Effective.lean) and the relevant
   correctness arguments separate from native execution.
3. **Prove the interpretation you use.** Share represented objects and
   capability-based constructions, not unstated model assumptions. Start with
   [membership relations](SetTheory/Membership/Relations.lean) and
   [stratification](Logic/Stratification.lean) where appropriate. Stratification
   is syntactic; a typed formula does not construct its witness. Named model
   and provider adapters are opt-in. PA need not go through a set theory;
   pure NF is independently supported without NFU or Cantorian Sets. Add optional
   axioms in their own extensions, not the base theory.
4. **Keep literal artifacts with the machine.** Its table, decoder choices,
   exact trace, final statement and proof-specific calibration are owned by
   that package. A new presentation or interpretation needs its own
   correspondence proof; the existing native run certificate can be reused
   when it describes the same run.

The [two-state walkthrough](../.github/tests/Machine/NewMachine.lean) is the
shortest starting point. The
[external compatibility test](../.github/ci/external/README.md) builds a
separate package against a source export and is not a machine registry. An
external client can run Lake directly.

## What to depend on

Prefer the narrowest documented import and the statements exercised by its
[consumer fixtures](../.github/tests). OpenTuring is in beta: public names,
imports, and argument lists may change to simplify the library. Migrate all
in-repository consumers, tests, docs, and audits together. Keep the mathematical
guarantees and supported theory variants.

[`OrdinarySyntax`](Arithmetic/Interpretation/OrdinarySyntax.lean) provides
`tplFor`, `pushVFor`, and `GxFor` for any free-variable type. Use the expected
result type to infer that type, or pass `(ξ := …)` explicitly. The
[consumer fixture](../.github/tests/Arithmetic/OrdinarySyntaxAPI.lean) exercises
both `ℕ` and `Empty`.

Import what you use directly, pin the revision and run your clients when
upgrading. Publication CI reports changes to the exported surface for review;
it does not block on backward API compatibility.

Keep a declaration here if it would still be a useful theorem, executable
abstraction, or certified representation without its first machine client.
Keep concrete tables, row selections, decoder addresses, startup certificates
and the assembly of a specific machine theorem with that machine. A fixed
mathematical presentation can be useful independently of any machine; it
does not need to parameterize every possible theory.

## Install a component dependency

To see what a module pulls in, run
`python3 .github/ci/check_library.py --component OpenTuring.Machine.Packed.BinaryTable`.
The same check verifies that project-local `assert_not_imported` targets name
real source modules, including continuation lines. Lean checks the actual import
boundary but does not diagnose a misspelled negative target.
Repeat `--component` to compare imports. Add `--build-log PATH` for timings from a captured
Lake build. Cached modules have no observed duration. Maintainers can build everything with
`lake build OpenTuring` and check the walkthrough with `lake env lean .github/tests/Machine/NewMachine.lean`.

For a local checkout next to the consuming project, create `lakefile.toml`:

```toml
name = "Example"

[[require]]
name = "OpenTuring"
path = "../OpenTuring"

[[lean_lib]]
name = "Example"
```

Copy the checkout's `lean-toolchain` to the project, and create `Example.lean`:

```lean
module
import OpenTuring.Machine.PartialRun

example : OpenTuring.PartialRun.advance (fun n : Nat => some (n + 1)) 0 3 = some 3 := rfl
```

Run `lake build Example` in that project. For a published Git revision, replace
the `path` entry with the following, substituting the full 40-character commit
SHA that contains the components being used:

```toml
git = "https://github.com/jamesyc/OpenTuring.git"
rev = "FULL_COMMIT_SHA"
```

The root package requires vendored Foundation, which pins mathlib. Individual
imports build only their module dependencies. Lightweight components can use
Lean alone even though Lake resolves the dependencies of the whole package.
For the Lean-only example above, resolve dependencies without downloading
mathlib's full binary cache, then build just the example module:

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake build +Example
```

This still resolves (and, when missing, fetches) the pinned package sources.
Keep the default cache behavior when building components that import mathlib.

A host may declare the supported Foundation and mathlib snapshots itself before
requiring OpenTuring. The `host` consumer group checks that configuration using the
vendored Foundation path and the root manifest's mathlib revision. These checks
do not establish compatibility with arbitrary replacement versions or patches;
build the desired components and run their consumers when changing a provider.

For an isolated source bundle, run `bash OpenTuring/export.sh --library NEW_DIRECTORY`
from the checkout root. The exported root README links to the installation recipe,
component selector and external examples. Keep the exported `.gitattributes` when placing the bundle
under Git. It pins LF for text (including hash-indexed Lean and vendor sources)
and preserves literal transition tables and row inputs byte for byte, even with
`core.autocrlf=true`. Re-check out existing CRLF working copies in a fresh directory
before verifying source hashes.
CI checks individual imports in fresh consuming projects and exercises the Git
installation recipe at the checked commit. Each case measures a build with no
OpenTuring artifacts and verifies its exact compiled import closure. To benchmark
a second, warm build, add `--warm` to `check_consumers.py`. Dependencies can be cached in both.
Lake's job count includes cached work. The separate build count records only
the jobs Lake reports as built.

Run `python3 .github/ci/check_consumers.py` for the public cases. Select
`--group minimal` for imports that use only Lean, Std and Init outside OpenTuring,
`--group library` for the remaining public cases, or `--group host` for predeclared
providers.
Use `--case NAME` one or more times to select individual cases. The case names and
their imports are defined by the [consumer matrix](../.github/ci/check_consumers.py).
With `--git-ref`, the default public selection runs the Git-installable groups;
the host-provider case uses a local exported snapshot and is selected separately
without that option. For a library source edit, publication CI runs all local
fixtures and isolates consumers whose import closures intersect the edit,
plus the host, the Git sentinels (`run`, `nf`, `nf-cs`) and the combined
`external:future-consumer` package. Uncertain inputs, weekly and manual
runs use the full consumer matrix. To reproduce just the latter two Git cases,
use `--group minimal --case nf --case nf-cs --git-ref FULL_COMMIT_SHA`.

## Choose an entry point

| What you have | What to import | What you get |
| --- | --- | --- |
| A binary table with numbered or named states | [Transition](Machine/Binary/Transition.lean) for the data, [Binary](Machine/Binary.lean) for tape execution | A partial transition function. Add a [state encoding](Machine/Binary/StateEncoding.lean) to generate formulas. |
| Packed bits, decoded row pairs, or a symbolic table to pack | [`OpenTuring.Machine.Packed`](Machine/Packed.lean), [`OpenTuring.Machine.Packed.Table`](Machine/Packed/Table.lean), or [`OpenTuring.Machine.Packed.BinaryTable`](Machine/Packed/BinaryTable.lean), respectively | An executable machine indexed by row format. For proofs that transfer between representations, use [`OpenTuring.Machine.Correspondence`](Machine/Correspondence.lean). |
| A known startup run, a Boolean decoder check, or a local tape pattern | [`OpenTuring.Verification.PackedReplay`](Verification/PackedReplay.lean), [`OpenTuring.Verification.VerifyInterval`](Verification/VerifyInterval.lean), or [`OpenTuring.Machine.DecoderWindow`](Machine/DecoderWindow.lean), respectively | A certified endpoint, a theorem for every index in a range, or a tape fragment valid for arbitrary tails. |
| An abstract step function and a machine implementing it | [`OpenTuring.Machine.PartialRun`](Machine/PartialRun.lean), [`OpenTuring.Machine.Reach`](Machine/Reach.lean), [`OpenTuring.Machine.Fragment`](Machine/Fragment.lean), [`OpenTuring.Machine.Simulation`](Machine/Simulation.lean) | Finite iteration, composition of execution fragments, and transfer of halting across implementations with different step counts. |
| A register program, renumbering, or jump optimization | [`OpenTuring.RegisterMachine.Basic`](RegisterMachine/Basic.lean), [`OpenTuring.RegisterMachine.Renaming`](RegisterMachine/Renaming.lean), or [`OpenTuring.RegisterMachine.Bypass`](RegisterMachine/Bypass.lean) | Supply register and label types and an instruction for each label. Reuse execution, renaming, and halting preservation under verified jump bypass. |
| A register program described as a binary tree | [`OpenTuring.RegisterMachine.Tree.Checked`](RegisterMachine/Tree/Checked.lean) | Use `ProgramTree.branch` to compute cached subtree sizes. `ProgramTree.check` returns either a resolution error or a certificate. Use `Checked.program` for a fully resolved tree. For reachable sites only, [`CheckedFrom`](../.github/tests/RegisterMachine/CheckedRegisterTree.lean) takes an initial site and a proof that each step stays in the checked set. For shared subtrees, [indexed DAG lookup](RegisterMachine/DAG/Indexed.lean) agrees with lookup in the unfolded tree, including when using checked cached sizes. `IndexedDAG.prepare` computes and checks a reusable count array; pass it to `lookup`, `locate` and `instruction?` to resolve directly on the DAG. Build a total `CheckedProgram` either with `checkProgram` or with a compositional `ResolvedSubtree` proof. For structured execution, [tree navigation](RegisterMachine/Tree/Navigation.lean) relates child paths and scoped exits to numbered instructions. |
| Terms, rewrite rules, or a trial decoder | [`OpenTuring.Rewriting`](Rewriting.lean), [`OpenTuring.Search.RewriteClosure`](Search/RewriteClosure.lean), [`OpenTuring.Search.Scheduler`](Search/Scheduler.lean) | Term and context operations, transport of finite derivations through an encoding, and fair enumeration of numerical trials. |
| Tokens or numerical proof codes | [`OpenTuring.Encoding.Words`](Encoding/Words.lean), [`OpenTuring.Encoding.Pairing.Cantor`](Encoding/Pairing/Cantor.lean), [`OpenTuring.Encoding.Words.Cantor`](Encoding/Words/Cantor.lean) | Prefix operations on token lists, exact numerical pairing and inverse laws, [positive pair enumeration](Encoding/Pairing/Cantor/Positive.lean), and serialization of token streams. |
| Postfix rows or a calculus closed under detachment | [`OpenTuring.Encoding.Postfix`](Encoding/Postfix.lean), [`OpenTuring.Calculus.Detachment`](Calculus/Detachment.lean), then [`OpenTuring.Search.ProofCommands`](Search/ProofCommands.lean) | Partial stack evaluation, semantic transport, administrative-header invariants, and compilation of derivations into finite source-command words. Supply a separate register or tape simulation. |
| Sorted pairs and singletons | [`Logic.Membership.SortedOperations`](Logic/Membership/SortedOperations.lean) | Interpret sorted pair formulas over a supplied domain and membership relation, including repeated coordinates. [Examples](../.github/tests/Logic/SortedOperations.lean) |
| Stratified membership formulas or a pure-NF model | [`OpenTuring.Logic.Stratification`](Logic/Stratification.lean), [`Axioms`](Theory/NF/Axioms.lean), or [`Semantics`](Theory/NF/Semantics.lean) | Pure NF comprehension and exact model equivalence, with no Cantorian imports. Optional [`Graphs`](Theory/NF/Graphs.lean) constructs inverse set graphs. |
| Internal finite cardinals, pure-NF Infinity, or a typed applicative chart | [`Theory.NF.FiniteCardinal`](Theory/NF/FiniteCardinal.lean), [`Infinity`](Theory/NF/Infinity.lean), or [`FiniteCardinal.Chart`](Theory/NF/FiniteCardinal/Chart.lean) | Actual finite-set induction and cardinal constructions derive Infinity and chart existence from the pure NF model fields. No CS axiom is imported. |
| Internal arithmetic or full PA in a pure-NF model | [`Theory.NF.Arithmetic`](Theory/NF/Arithmetic.lean) or [`PAInduction`](Theory/NF/PAInduction.lean) | Internal finite-cardinal naturals, actual set-graph recursion, homogeneous operation definitions, and induction for every PA formula. The arithmetic interface can also consume an explicitly supplied natural system. |
| A fixed membership sentence interpreting arithmetic in NF | [`Theory.NF.ArithmeticReading`](Theory/NF/ArithmeticReading.lean), or [`ArithmeticSoundness`](Theory/NF/ArithmeticSoundness.lean) | A scope-checked, model-independent finite-cardinal translation and its interpretation in every NF model; a separate, explicit standard Σ₁-soundness hypothesis. |
| A core NFU model or its Boolean applicative interpretation | [`Theory.NFU.Semantics`](Theory/NFU/Semantics.lean), [`ApplicativeComprehension`](Theory/NFU/ApplicativeComprehension.lean), or [`Infinity`](Theory/NFU/Infinity.lean) | Guarded extensionality and stratified comprehension; actual internal Infinity from the Boolean applicative laws. Optional [`ApplicativeCantorian`](Theory/NFU/ApplicativeCantorian.lean) adds the proved readback-to-CS construction. See the [component guide](Theory/NFU/README.md). |
| Already stratifiably definable NFU graph classes, raw relation codes, or a fixed inductive set | [Graph collections](Theory/NFU/GraphCollections.lean), [raw relation codes](Theory/NFU/RawRelationCodes.lean), [fixed Infinity](Theory/NFU/FixedInfinity.lean) | Raw representatives need core NFU on a nonempty domain, not CS. A fixed inductive set additionally needs adjunction Infinity. A raw representative need not itself be fixed. |
| Fixed graph types, class comprehension, or the NFU+Infinity+CS interpretation of ZF | [`Theory.NFU.CantorianRanks`](Theory/NFU/CantorianRanks.lean), [`ClassComprehension`](Theory/NFU/ClassComprehension.lean), or [`FixedZF`](Theory/NFU/FixedZF.lean) | Actual rank initiality and projection, first-order classes with represented class parameters, and a model of the existing ordinary ZF axiom predicate. Class comprehension itself does not import Infinity or ZF. |
| Ordinal-class partitions or uniform preparation | [`Classes.Partition`](SetTheory/Classes/Partition.lean), [`Preparation`](SetTheory/Classes/Preparation.lean), or [`ConstructiblePreparation`](SetTheory/Classes/ConstructiblePreparation.lean) | Internal ordinal samples, coherent recurrence, two-stage homogeneity, and least selection from internally ranked predecessor sets. The generic components are independent of NF and CS; [`NFU.Preparation`](Theory/NFU/Preparation.lean) supplies the actual NFU+Infinity+CS instance. |
| Constructible condensation or closed-pool ladders | [`Classes.Coded.Condensation`](SetTheory/Classes/Coded/Condensation.lean), [`ConstructibleClosedPools`](SetTheory/Classes/ConstructibleClosedPools.lean), or [`ConstructibleLadder`](SetTheory/Classes/ConstructibleLadder.lean) | Actual small witness hulls, internally coded satisfaction and collapse, hereditary-size bounds, and uniform represented prefixes at arbitrary internal ordinal heights. [`Order.ClosedPools`](SetTheory/Order/ClosedPools.lean) and [`ClosedLadders`](SetTheory/Order/ClosedLadders.lean) expose reusable interfaces independent of NF and CS. |
| Supported towers and internally finite common frames | [`Supported.Tower`](SetTheory/Supported/Tower.lean), [`TowerChainSupports`](SetTheory/Supported/TowerChainSupports.lean), and [`TowerMixedSupports`](SetTheory/Supported/TowerMixedSupports.lean) | Constructed stage operations, derivative-chain actions, and least common closed supports for represented internally finite families. The host ZF model and closed ladder are explicit. |
| Transport through represented recursive evaluation | [`Recursion.PositionedEvaluationTransport`](SetTheory/Recursion/PositionedEvaluationTransport.lean) | A definable relation preserved by defaults, child positions, and selection is preserved by evaluation at every internal ordinal code; functional equivariance is a specialization. |
| Recover arguments of a four-slot Herbrand instance | [`FirstOrder.InternalHerbrand.FourArguments`](FirstOrder/InternalHerbrand/FourArguments.lean) | Over IΣ₁, read one certificate or recover a clause and arguments for every member of an existing expansion. Normalizing a refutation still uses PA. [NF](../.github/tests/Theory/NFFiniteHerbrand.lean) · [Applicative](../.github/tests/Calculus/ApplicativeFirstOrder.lean) |
| Quote a finite list of open Herbrand matrices | [FiniteContext](FirstOrder/InternalHerbrand/FiniteContext.lean) | Prefix closure for any arity over IΣ₁. Refutation normalization remains a separate PA theorem. |
| Restrict a bounded finite-clause truth witness | [`NF.FiniteAxioms.NumericalLocality`](Theory/NF/FiniteAxioms/NumericalLocality.lean) and [`FiniteSatisfaction.Restriction`](Theory/NF/FiniteAxioms/FiniteSatisfaction/Restriction.lean) | Atom-local evaluation, smaller-cutoff restriction, and a witness in the host powerset of the cutoff. These preserve supplied witnesses; they do not assert finite-bank existence. |
| Ordinary proofs over NFU | [`NFU.Foundation.Theory`](Theory/NFU/Foundation/Theory.lean) and [`Completeness`](Theory/NFU/Foundation/Completeness.lean) | Exact interpretation of the NFU set-predicate syntax in the existing Foundation proof calculus. [Infinity](Theory/NFU/Foundation/Infinity.lean), [CS](Theory/NFU/Foundation/Cantorian.lean), and their [composition](Theory/NFU/Foundation/InfinityCS.lean) are separate extensions. [Coding](Theory/NFU/Foundation/Coding.lean) and [primitive recursion](Theory/NFU/Foundation/Primrec.lean) provide the finite signature's syntax interfaces. |
| Cantorian sets or the full CS axiom over a selected base | [`OpenTuring.SetTheory.Cantorian.Basic`](SetTheory/Cantorian/Basic.lean), [`Sentence`](SetTheory/Cantorian/Sentence.lean), or [`Extension`](SetTheory/Cantorian/Extension.lean) | Internal singleton images and graphs, a scoped CS sentence, and arbitrary-base composition. Import [`Theory.NF.CantorianSets`](Theory/NF/CantorianSets.lean) for the optional NF+CS specialization. |
| A halting claim or an observation during execution | [`OpenTuring.SetTheory.BinaryHalting`](SetTheory/BinaryHalting.lean), [`OpenTuring.SetTheory.PackedHalting`](SetTheory/PackedHalting.lean), [`OpenTuring.SetTheory.BinaryObservation`](SetTheory/BinaryObservation.lean) | A membership sentence and a theorem relating its standard-model truth to the corresponding native execution. |
| An arithmetic clock, or arithmetic interpreted in another language | [`OpenTuring.Arithmetic.StandardRun`](Arithmetic/StandardRun.lean) for the clock, [`OpenTuring.Arithmetic.Interpretation.DomainSemantics`](Arithmetic/Interpretation/DomainSemantics.lean) for domain semantics, or [`OpenTuring.Arithmetic.Interpretation.StandardSyntax`](Arithmetic/Interpretation/StandardSyntax.lean) for quoted syntax | Relate a packed run to its arithmetic clock, or transport evaluation through a supplied interpretation. |
| A theory and a refutation or independence argument | [`OpenTuring.Logic.Refutation`](Logic/Refutation.lean), then the relevant theory module, such as [ZF](Theory/ZF), [I3](Theory/I3), [I0](Theory/I0), or [Berkeley](Theory/Berkeley) | Turn an implication from internal refutation into a consistency argument, or a proof transfer into an unprovability result. |

## From a table to a sentence

**Zero-reserved input.** Use [`OpenTuring.Machine.Offset`](Machine/Offset.lean) if the table represents an absent transition by zero and each active digit by `1 + 4*next + 2*right + write`. Use `Table.ofBits` for a raw numeral, or construct checked rows with `transition` and combine them with `Table.ofRows`. `transition` rejects digits outside the reserved-zero format; `Offset.step` accepts the distinct `Offset.Table` type; execute it with `PartialRun.advance (Offset.step table) start count`. The shift-based lookup agrees with the division-based lookup. Use `Window.runUntil` to stop at a designated state or the right edge of a finite window. The result distinguishes a stop, right edge, missing left cell, exhausted fuel and halt. `runUntil_sound` gives the exact run length of a successful `.forget` projection within the supplied fuel, and `Window.run_extend` lifts the run to arbitrary outer tails. Use `haltsDef_nat` for standard-model truth and `model_window_run` for model-valued tape tails. [Window traversal](Machine/Offset/WindowWalk.lean) · [Standard arithmetic](Arithmetic/Offset/StandardRun.lean) · [Model replay](Arithmetic/Offset/Window.lean)

**Blank tape.** Import [BinaryHaltingFormula.Syntax](Logic/BinaryHaltingFormula/Syntax.lean) for sentence construction. For a table on `Fin n`, use `Action.checked` for numeric destinations and `binaryHaltingSentence (.fin n) table start` for the closed sentence. For custom labels, replace `.fin n` by a `StateEncoding` with an ordered list, a coverage proof, `code : Q → Nat` and a proof of injectivity. The list controls row order. Codes can be sparse. Sentence construction needs only Lean and Std. The optional [Mathlib adapter](Machine/Binary/StateEncoding/Embedding.lean) provides `StateEncoding.ofEmbedding` and `labels.embedding`.

The returned `Membership.Sentence` carries its scope proof. Apply [`eval_binaryHaltingSentence_iff_execute`](SetTheory/BinaryHalting.lean) to its `.formula` to relate truth in Mathlib’s cumulative hierarchy to execution. The [walkthrough](../.github/tests/Machine/NewMachine.lean) uses `⟨3, rfl⟩` for two transitions followed by an undefined row. Provability in a theory requires a separate argument.

**Numerical time bounds.** [History syntax](Arithmetic/Model/BinaryHistory/Syntax.lean)
constructs `haltsWithin M b` without importing PA proofs. The bound includes
the terminal move. For example, a machine that halts on its first row takes one
tick. [`haltsWithin_iff`](Arithmetic/Model/BinaryHistory/Bounded.lean) proves
that the sentence holds in any PA model exactly when the native machine halts
within the external numeral `b`. Use `standard_prefix` to read a standard index
of a possibly nonstandard trace.

For a closed membership sentence, [BinaryBounds](SetTheory/BinaryBounds.lean)
offers `machineBound M b` for one table and `upperBound n b` for every table
with `n` working states. The antecedent of `machineBound` deliberately keeps
the original unary syntax used by the padding and independence proofs.
Apply `reads_upperBound` to select a table without
expanding the [finite enumeration](Machine/Binary/Terminal/Enumeration.lean).
[`OmegaPresentation.eval_boundedHalt`](SetTheory/Arithmetic/BoundedHistory.lean)
interprets the bound in a set model's arithmetic. If you have native
nonhalting and ZF cannot prove the negation of the blank-tape halting sentence,
[`numerical_bound_of_unprovable_nonhalting`](Theory/ZF/Independence/NumericalBounds.lean)
rules out provable numerical bounds at every larger or equal state count.

[Chunked lookup](Encoding/LookupTree/Chunks.lean) turns bounded indices in a
flat sequence into checked tree reads by quotient and remainder, with any
positive width and a possibly short final chunk.

For **control graph** coverage, [Accessibility](Machine/Binary/Terminal/Accessibility.lean)
computes a visited-state bit mask from the literal table and a chosen start.
`TM.all_accessible_of_mask` checks every working label and the halt label,
allowing either symbol at each edge. This does **not** show that a single tape,
let alone the blank one, visits those labels.

[Padding](Machine/Binary/Terminal/Padding.lean) preserves the native trace.
For arbitrary membership structures, [BinaryPadding](SetTheory/BinaryPadding.lean)
transports histories forward. For another code-preserving relabeling use
[`history_of_table_map`](SetTheory/BinaryHistory.lean), or supply step, initial
and terminal implications directly to `HaltingHistory.map`.

**Custom input and observations.** Import [observation syntax](Logic/BinaryEndpoints/Syntax.lean)
for a scope-checked test such as `Observation.atConfiguration labels q left right`.
For execution semantics, give `binaryObservationSentence` an initial zipper and a test of type `Observation`. It receives three bounded levels. To observe a state and the left stack, combine `Observation.atState` and `ScopedFormula.compactNumeral` with `.both`, then combine `Observation.reads_atState` and `Observation.reads_left` with `Observation.Reads.both`. The nearest cell on each side is the low bit. The scanned bit starts the right stack. Far-end blanks and the absolute head position do not affect the formula. [The endpoint example](../.github/tests/Machine/Observation.lean) proves exact reachability of a state and a left stack. The observed state can still have outgoing transitions. [Endpoint builders](Logic/BinaryEndpoints.lean) · [Execution theorem](SetTheory/BinaryObservation.lean)

**Changing the transition formula.** The default is `HistoryEdge.flat labels table`.
Use [`HistoryEdge.grouped labels table`](Logic/GroupedBinaryStep/Syntax.lean) to emit
one source numeral per state. Both use compact numerals. Grouping saves a test
when both transitions exist but adds one when both are missing.
Pass the edge to `binaryHaltingSentenceWith` or
`binaryObservationSentenceWith`. For a new encoding, supply a [`HistoryEdge`](Logic/BinaryHistoryFormula/Scoped.lean)
on two bounded configurations and prove `HistoryEdge.Reads` for your table.
The same local proof gives `eval_binaryHaltingWith_iff_execute` and
`eval_binaryObservationWith_iff_execute`. The two `SentenceWith_congr` theorems
compare encodings in an arbitrary membership structure.
[Construction](../.github/tests/Logic/GroupedSyntax.lean) · [Both encodings](../.github/tests/Logic/HistoryEncoding.lean)

For checked conversion between Offset and Packed semantic rows, import [`OpenTuring.Machine.Offset.Packed`](Machine/Offset/Packed.lean). `Offset.Table.fromPacked` encodes the working rows of any packed format and reports the first offset-overflow index and action. Its successful result supplies `PackedAgreement`, whose `step_map`, `run_map`, and `halts_iff` preserve execution from any initial tape. The agreement explicitly requires active rows below the packed boundary and absent offset rows beyond it. Row conversions use the shared `Packed.Row` fields, with inverse theorems for successful conversions. [Boundary and overflow examples](../.github/tests/Machine/OffsetPacked.lean)

**Packed input.** [`Machine.checkLiteral`](Machine/Packed/Table.lean) returns a canonical table or the active row count and excess high bits. Use `Machine.ofCanonicalLiteral` when you already have the bound. `Machine.ofLiteral` accepts raw bits. For a particular source table use `Machine.ofTransitions_sourceIdentity` and check the file bytes separately. For a partial binary table, [`Machine.ofBinaryTable`](Machine/Packed/BinaryTable.lean) checks target capacity and enforces two active rows below the working boundary and none above it.
`Machine.ofBinaryTable_sourceIdentity` compares the result to independently supplied rows.
`Table.SourceIdentity.unique` identifies canonical tables with the same ordered rows and count.
For a binary terminal machine, [`TM.toPacked?`](Machine/Binary/Terminal/PackChecked.lean)
checks target capacity and certifies agreement and canonicality without discarding the final action.

Use [`packedHaltingSentence m`](Logic/PackedHaltingFormula.lean) for a blank start at state zero, and [`eval_packedBlankHaltingCompact_iff_run`](SetTheory/PackedHalting.lean) for its execution theorem. [Run correspondence](Machine/Correspondence.lean) preserves exact times. The [arithmetic clock](Arithmetic/StandardRun.lean) accepts the same format. `StandardMachine` has nine target bits.

An explicit terminal transition writes and moves before halting. [`TM.project_steps`](Machine/Binary/Terminal/Projection.lean) relates those configurations to a partial table, and `TM.halts_iff_partialTable` transports halting.

For direct packed replay of a native terminal machine, supply
[`Terminal.PackedAgreement`](Machine/Binary/Terminal/Packed.lean): the working-state
count agrees and each working row has exactly the encoded destination, write,
and direction. `PackedAgreement.step` and `.steps` preserve each native tick
under `ZConfig.pack`. A terminal destination is encoded as the working-state
count; its final write and move occur before packed execution becomes undefined.
`totalPackedStep` then stutters to match the native total runner. `.replay`
transports a successful `PartialRun.advance`, and `.prefix_not_halted` uses a
live checked endpoint to rule out halting at every earlier or equal time.
The packed endpoint records the tape relative to the head, not its absolute
integer position. [Terminal-action consumer](../.github/tests/Machine/TerminalPacked.lean)

**Building membership formulas.** Use `Membership.ScopedFormula depth` to build at a known binder depth; `Membership.Sentence` is `ScopedFormula 0`. A binder supplies its own level, and `x.weaken` carries an outer variable under the next binder. For example, `eachIn a.weaken fun x => mem x b.weaken` binds an element of an outer set while keeping the target set in scope. The [subset example](../.github/tests/Logic/ScopedFormula.lean) checks that the generated syntax is exactly the historical subset formula. Use `Level.ofNat?` for levels read from input. The result includes a scope proof for its underlying `formula`. `ScopedFormula.rename` takes a map between finite variable sets, `weaken` adds an innermost slot, and `instantiate` substitutes an existing free variable for that slot. [Scoped syntax](Logic/Membership.lean) · [Builders and operations](Logic/Membership/ScopedFormula.lean)

`ScopedFormula.eval` takes exactly `Fin depth → V`; evaluating a closed sentence needs no default element or `Nonempty V` assumption. `eval_iff_eval` compares this with the raw evaluator when a total assignment agreeing on those slots is supplied. The `UncheckedSetFormula` constructors retain separate scope obligations. The optional [`Membership.Foundation.Scoped`](Logic/Membership/Foundation/Scoped.lean) module provides `toFoundation`, `fromFoundation`, and evaluation comparisons for the Foundation backend; its model comparisons state their nonempty-carrier assumption explicitly.

**Numerals in membership histories.** `ScopedFormula.numeral` now calls
[`ScopedFormula.compactNumeral`](Logic/Membership/CompactNumeral.lean). This
applies to state labels, destinations, missing rows and finite tape inputs
and observations. It does not renumber states or change the tape code.
For a positive numeral the formula asks for an empty object and a path of
exactly `n` successor steps. To double a path from `a` to `b`, choose a midpoint
`m` and require the half-path formula for every pair equal to `(a,m)` or
`(m,b)`. This uses one copy of the half-path, not two. For an odd length,
append one successor. The proof works for arbitrary membership relations
without assuming unique witnesses or an internal arithmetic model.

Zero costs four constructors. Starting at 18 for the leading one, each
following bit adds 11 nodes for a zero or 25 for a one. Thus 24 one bits
cost 593 nodes instead of `14 * (2^24 - 1) + 4 = 234881014` in unary.
This measures expanded syntax, not the cost of evaluating quantifiers.
[Exact sizes](Logic/Membership/CompactNumeralSize.lean) · [Sparse labels and tape tests](../.github/tests/Logic/CompactHistory.lean) · [Measurements](../.github/benchmarks/README.md)

**Matching existing proofs.** The raw `UncheckedSetFormula.numeral`,
`binaryHalting` and `packedHalting` retain their unary syntax. For exact
formula equality use `ScopedFormula.numeralUnary`, `binaryHaltingSentenceUnary`
or `packedHaltingSentenceUnary`. The edges `HistoryEdge.flatUnary` and
`groupedUnary` only select the rows; they do not change the endpoints.
Use `UncheckedSetFormula.binaryObservationUnary` with the original terminal
test to reproduce a whole observation. For truth rather than syntax, use
[`binaryHaltingSentenceWith_iff_binaryHalting`](Logic/BinaryHaltingFormula.lean),
[`eval_binaryObservation_iff_unary`](Logic/BinaryEndpoints.lean) or
[`eval_packedHaltingCompact_iff_packedHalting`](SetTheory/PackedHalting.lean).

## From a trace to a simulation

Choose whether to execute exactly `n` transitions, search from the initial state through step `n`, or start testing after the first step. The execution guide gives the zero-fuel behavior, the diagnostic outcomes for partial runs, and the exact native cost of symbolic scans. [Machine execution contracts](Machine/Execution.md)

- **A clock that freezes on a missing transition.** Use [`PartialRun.freeze`](Machine/PartialRun.lean) for a total clock. `freeze_of_advance` keeps the exact time of any successful run. To recover a run at that same time with `advance_of_freeze`, show the final state is still active. A clock may keep showing the same halted state long after the last successful step.
- **One closed run.** For a goal of the form `PartialRun.advance (Packed.step machine) start steps = some finish`, use `replay_segment` with a positive chunk size. You supply both checkpoints and the exact step count. The tactic evaluates candidate endpoints and constructs a kernel-checked proof for each chunk. Append `balanced` for a shallower join tree. [Measured tradeoffs](../.github/benchmarks/README.md) [Replay checks](../.github/tests/Machine/PackedReplay.lean)
- **Exact zipper runs.** For `m.zsteps steps start = finish`, use [`replay_zipper 256`](Verification/ZipperReplay.lean) with a positive chunk size and a `meta import` of the machine module. Every segment is kernel-checked, including head position and blank padding. [Examples](../.github/tests/Machine/ZipperReplay.lean)
- **Reachability in a partial transition system.** `PartialRun.Moves` includes the initial state, and `PartialRun.Positive` requires a defined first step. Their `iff_advance` theorems identify each relation with an exactly counted run. The structured compiler uses these same relations for its path states. [Reachability](Machine/Reach.lean)
- **A structured program with its own register names.** `OpenTuring.Compiler.Program Reg` and `Op.effect` accept any register type with decidable equality. Register domains are explicit; a concrete caller supplies `Fin count` or its own register type. Supply an injective allocation to `Executes.allocate_frame` to recover the original logical execution and preserve every physical register outside the mapped footprint. An allocation that reuses a physical register across roles requires a separate proof about when those roles are live. [Allocation and frame theorem](Compiler/Allocation.lean) · [One, twelve, and Boolean registers](../.github/tests/Search/StructuredAllocation.lean)
- **A sequence of known checkpoints.** Give `OpenTuring.PartialRun.Schedule.check` a partial step, an endpoint comparator, a start state, and a list of (segment length, endpoint) pairs. Prove the comparator sound once. The checked schedule gives the complete run (`Valid.advance_eq`), halting equivalence (`Valid.halts_iff`), and backward transport along each segment (`Valid.backward`). For named registers, use `State.checkEqOn` with a list covering every register. For `Fin`, use `State.checkEq`. [Checkpoint schedules](Machine/Checkpoints.lean) · [Register checkpoints](RegisterMachine/Checkpoints.lean)
- **A structured register tree.** `instruction?` distinguishes an explicit halt from an unresolved instruction. `resolutionError?` checks structure and reports the first failing PC, with its path when available. For a large tree, use `resolutionError?_eq_none_iff` to combine structural validity with range certificates for instruction resolution. For a selected set of sites, use `CheckedFrom` to record that the initial PC belongs and that execution stays inside. `run_resolves` then covers every reached site. Use the [leaf resolution lemmas](RegisterMachine/Tree/Navigation.lean) to obtain the instruction at a path in execution proofs. The decrement lemma gives both successors. For a whole subtree, instantiate [`SubtreeExecution`](RegisterMachine/Tree/Execution.lean) with your register values, reachability relation, and halting predicate. Its sequencing rules compose normal exits, breaks, and continues. Use `ProgramTree.inline_bypasses` and `halts_bypass_iff` for single-jump inlining. To replace zero-depth breaks by right-sibling jumps, certify `tree.safeNop false = true` and use `normalizeNop_instruction?` or `normalizeNop_program` to preserve resolution under any register map. [No-op normalization](RegisterMachine/Tree/NormalizeNop.lean) When different parents share the same node, use `IndexedDAG` with backward references. Its leaf count and lookup agree with the unfolded `ProgramTree`. Supply `CheckedCounts` to look up a leaf without recounting shared children. `checkProgram` resolves every expanded program counter and reports all unresolved counters; it does not construct the unfolded tree, but still performs a check per expanded counter. `ResolvedSubtree.leaf` and `.branch` instead compose proofs under a path context, and `CheckedProgram.ofSubtree` turns a root proof into the same total-program interface. Reusing a shared subtree proof requires stating it for the relevant path contexts. [Indexed DAG](RegisterMachine/DAG/Indexed.lean) · [Tree resolver](RegisterMachine/Tree.lean) · [Consumer](../.github/tests/RegisterMachine/RegisterTree.lean)
- **Arithmetic loops in a register tree.** [ModelTree.Loops](RegisterMachine/ModelTree/Loops.lean) proves transfer and destructive copy into two accumulators over any PA model. Give `Loops.countdown` a definable register file indexed by fuel and offset, a zero exit, and one loop pass taking `(n+1, a)` to `(n, a+1)`. It proves `(n, a)` exits at `(0, a+n)` by internal induction at fixed entry and exit labels. [ModelTree.Cantor](RegisterMachine/ModelTree/Cantor.lean) uses that same invariant to unpair and pair along opposite Cantor edges. Supply the local wrap and within-diagonal transitions and your register layout. [Consumer](../.github/tests/RegisterMachine/ModelTreeLoops.lean)
- **Many independent sites.** Supply a Boolean predicate on natural indices. The command `verify_interval name low high leaf using predicate` takes literal bounds and a positive leaf size and proves `Interval predicate low high` on the half-open range `[low, high)`. Pick the leaf size for the cost of your decoder. Use `Interval.join` for adjacent certified ranges. Your proof still connects the predicate to the decoder property you need. [Interval command](Verification/VerifyInterval.lean) · [Interval lemmas](Verification/Interval.lean)
- **Postfix row generators.** [CantorStack](RegisterMachine/CantorStack.lean) is an optional eight-register backend. Supply a label map and prove the instruction shapes. [Postfix](RegisterMachine/CantorStack/Postfix.lean) lifts token evaluation to native walks over any saved-stack exterior; [RowLoop](RegisterMachine/CantorStack/RowLoop.lean) composes certified batches, saving the final result at positive ranks but leaving it live in T at rank zero.
- **Framed command plans and refill.** [CommandPlans](RegisterMachine/CantorStack/CommandPlans.lean) composes a native command walk, pop alarm, resume and refill into one finite-plan proof and an exact scheduler simulation. The client supplies its rows, alarm, length law, and native endpoints. The final pop can expose a bottom marker without observing it. [Boundary examples](../.github/tests/RegisterMachine/FramedCommandPlans.lean)
- **Indexed control graphs.** For a partial register decoder, `Observable.successors` checks that two instructions agree on the register and both branch targets. Supply the roots, an indexed row accessor, and a proof that each accepted target has the same outgoing edges as its representative. `IndexedSuccessors.closed` then proves closure from the checked interval. [Observable instructions](RegisterMachine/Observable.lean) · [Indexed successors](Verification/IndexedSuccessors.lean)
- **A local run inside a larger tape.** Supply entry and exit windows and a successful `runToMatch` calculation. `DecoderWindow.fragment_of_match` gives a fragment that preserves arbitrary surrounding tails. Chain fragments with `Fragment.seq`. [Decoder windows](Machine/DecoderWindow.lean) · [Fragment composition](Machine/Fragment.lean)
- **A tape with variable-length unary blocks.** Describe each side as a list of literal bits and `.rep i` atoms, where the valuation gives the length of block `i`. Give `symStep` the packed machine and the straight-scan rows and carry states it may use. Either list can be empty. Prove the scan law for each listed entry. Give `PartialRun.searchAfterFirst` your symbolic step function, stop predicate and transition budget. A successful result gives a trace via `searchAfterFirst_trace`, and `Trace.realizes` interprets it for every valuation on natural tapes. The arithmetic interpretation supports every row format, including scans whose block lengths live inside the arithmetic model. `WordReading` provides the shared proofs for shifting a mark past a block and normalizing tape sides. [Three- and twelve-bit replay](../.github/tests/Machine/PackedTapeReplay.lean) [Symbolic steps](Machine/Tape/Symbolic.lean) · [Trace and replay](Machine/Tape/SymbolicTrace.lean) · [Natural semantics](Machine/Tape/SymbolicRun.lean) · [Model semantics](Machine/Tape/ModelReplay.lean) · [Example with empty scan lists](../.github/tests/Machine/SymbolicTape.lean)
- **Only part of a register decoder.** [SupportMask](RegisterMachine/SupportMask.lean) works over register values with a chosen zero. [RegisterGuard](RegisterMachine/RegisterGuard.lean) cuts a program before a forbidden register operation. Use [`SupportedRoutes.check_iff`](RegisterMachine/Decoder/Supported.lean) to recover the selector and return obligations for each instruction. Increment sets the tested bit, zero clears it, and positive decrement keeps the original mask. Only the last route may be omitted, and only for a known-zero register. Prove support transfer separately. [`DecoderStepSoundness.forwardSimulation`](RegisterMachine/Decoder/Forward.lean) lifts finite runs without requiring a physical halt at a source cut point. It does not imply halting equivalence. [Std-only consumer](../.github/tests/RegisterMachine/PartialDecoder.lean)
- **Unary arithmetic with a custom handoff.** [UnaryHardware](RegisterMachine/Tape/UnaryHardware.lean) uses [transition rows](RegisterMachine/Tape/UnaryRows.lean) without importing tape replay. `checkChains` checks selection, `checkArithmeticCore` checks the 14 arithmetic rows, and `checkCore` adds both read loops. For native execution, supply the selector rows to [`NativeHandoff.select`](RegisterMachine/Tape/NativeHandoff.lean) and the core certificate to `increment`, `decrement_positive` or `decrement_zero`. Theorems stop at the raw success or zero frame, preserving the symbol and tape beyond the gate. Supply the remaining controller steps yourself. [Native example](../.github/tests/RegisterMachine/NativeHandoff.lean) · [PA-model handoffs](RegisterMachine/Tape/UnaryLocalArithmetic.lean) and [shared tape laws](RegisterMachine/Tape/UnaryTapeArithmetic.lean)
- **Unary arithmetic with a controller handoff.** [ControllerHandoff](RegisterMachine/Tape/ControllerHandoff.lean) composes checked selectors and arithmetic with caller-supplied success and zero return transitions. [OuterInstallation](RegisterMachine/Tape/OuterInstallation.lean) proves installation of a missing outer register from separately checked wiring. Both are parameterized by state and register counts; leaf transition checks remain with the caller.
- **Unary controller replay and simulation.** Use [Window](RegisterMachine/Tape/UnaryController/Window.lean) for checked finite windows and [FileRoutes](RegisterMachine/Tape/UnaryController/FileRoutes.lean), [Routes](RegisterMachine/Tape/UnaryController/Routes.lean), and [Simulation](RegisterMachine/Tape/UnaryController/Simulation.lean) for the optional unary controller backend. Supply the machine, window and checked handoff/exit data. [Prefix](RegisterMachine/Tape/UnaryController/Prefix.lean) lifts finite runs before installing the outer register, with an explicit register guard; it does not imply physical halting. This backend does not implement unconditional register jumps; other decoder backends are unaffected.

- **A register instruction at a decoder site.** For a direct decoder, give `DecoderSoundness.segmentSimulation` the predicate that certifies an instruction at a label (for example, `check pc instr = true`). Prove it holds on live labels, native steps preserve those labels, and the five instruction branches simulate the physical machine. Native `decNZ` takes its zero destination first. For a gate-based decoder, give `DecoderChecks` the selectors, return checks, and the payload passed from gate entry to return. Certify the live labels with `checkLiveSite`. Supply a relation between register and physical states and prove the five cases of `DecoderChecks.Sound` for increment, zero and positive decrement, jump, and halt. `segmentSimulation` then gives halting equivalence from a related live start. [Executable checks](RegisterMachine/Decoder.lean) · [Soundness theorem](RegisterMachine/Decoder/Soundness.lean) · [Named-label consumer](../.github/tests/RegisterMachine/RegisterDecoder.lean) · [Unary register frames](RegisterMachine/Tape/UnaryFrame.lean) For a unary layout, [`UnaryLayout.sound`](RegisterMachine/Tape/UnarySimulation.lean) derives the four instruction cases and halt case from a site check, a positive realization of each edge and a stop theorem. Supply an address map, bit encoding and width. The library tracks changes to slack and both decrement branches.
- **A window represented as two lists of bits.** Give `ListWindow.run` the local transition, stop predicate, fuel, and left and right lists. To lift the result to a full tape, prove `InteriorStep` for your embedding with arbitrary outer tape. `run_sound` permits a stop at the initial configuration. `run1_sound` gives a positive step count. For `runHalt_sound`, also show what a terminal transition means in your semantics. The active endpoint includes the scanned cell. To interpret the same window in a relational semantics, supply a one-step relation to `InteriorEdge` and fold the resulting counted path into your reachability proof. [List-window execution](Machine/ListWindow.lean) · [Soundness theorems](Machine/ListWindow/Soundness.lean)
- **Inlining a finite prefix.** For each state, show that a fast step equals the next slow step after some successful slow prefix. [`SegmentSimulation.of_prefix`](Machine/Simulation.lean) then gives halting equivalence via `.halts_iff`, even if the prefix ends at a halt. [Single jump](RegisterMachine/Bypass.lean) · [Jump chain](RegisterMachine/Compression.lean)
- **An entire implementation.** Choose a relation between abstract and concrete states. Show what happens at an abstract halt and how each abstract step reaches a related concrete state. `halts_of_segments` suffices for forward halting even with zero-cost steps. Positive progress for every simulated step gives `SegmentSimulation.halts_iff` from related starts. Its reverse implication constructs source termination by induction on the remaining target run. When source steps may be silent, `StutteringSimulation` permits zero-length segments only with strict descent in a caller-supplied well-founded rank; the rank may depend on both related states. Its `halts_iff` preserves and reflects halting without requiring every segment to be positive. [Silent-step contract](Machine/StutteringSimulation.lean) · [Consumer](../.github/tests/Machine/StutteringSimulation.lean) For a compiler with an intermediate machine, compose two such proofs with `SegmentSimulation.comp`. [Simulation theorems](Machine/Simulation.lean)

### When the implementation has structure

| What a new machine supplies | What the library proves |
| --- | --- |
| A partial register table, a jump budget, a starting label, and a set of labels closed under jumps | `followJumps` returns the last label and the reason it stopped. `JumpPath.run` replays those jumps in a program that agrees on the visited rows and preserves every register. At budget exhaustion the final row has not been inspected. [Bounded jumps](RegisterMachine/JumpPath.lean) |
| A total register table with jump chains, or a checked set of retained labels | `compressJumps` shortens chains that reach a non-jump within its budget. The original and compressed program halt from the same states, and a loop of only jumps keeps its original rows. For removing unreachable rows and renumbering, `Program.compact` takes closure of the retained labels and a numbering bijection. `run_compact` recovers every original configuration. [Jump-chain compression](RegisterMachine/Compression.lean) · [Restriction and renumbering](RegisterMachine/Restriction.lean) |
| A function recognizing whole register subtrees as tokens, and an execution rule for each recognized token | `ProgramTree.tokenize` tries whole-subtree recognition first and splits an unrecognized node. Use `tokenize_induction` with your sequencing rule to prove soundness for the complete token list. An unrecognized leaf fails. [Tree tokenization](RegisterMachine/Tree/Tokens.lean) |
| A symbolic tape prefix, block lengths in an arithmetic model, and an arbitrary encoded tail | `wordAfter` interprets the prefix in front of that tail. Append, marks, and cast lemmas connect the model proof to the natural tape calculation. [Open-tail model words](Machine/Tape/ModelWords.lean) |
| Transition rows for the unary register gates and the finite chain of scan states | Apply the chain scan, zero bubbling, copy-and-return, or zero-decrement theorem you need. Each theorem asks for its own row equalities and returns the final tape and head position. To verify the whole control table once, supply your state labels and transitions to `Hardware.checkRows`. `checked_of_checkRows` gives named facts for every scan and gate. [Hardware check](RegisterMachine/Tape/UnaryHardware.lean) · [Unary gate protocol](RegisterMachine/Tape/UnaryProtocol.lean) |
| A lexical register program, an entry PC, continuation labels, and evidence placing the program in your native rows | `Placed` checks routing independently of arithmetic. To lift a run through a model-finite loop, supply a definable entry invariant and its increment, decrement, and halt rules to `placed_sound`. [Placement](Compiler/LexicalPlacement.lean) · [Arithmetic soundness](Search/Arithmetic/LexicalPlacement.lean) |

**Comparing machine representations.** For a packed tape mirror, prove that both tables have the same working states and that each row preserves the write bit and destination while reversing the direction. This gives exact-step, run and halting correspondence for every tape. To run a finite register program on numeric labels and registers, show that the target agrees on each finite instruction. Registers outside the initial finite frame start at zero. [Packed reflection](Machine/Packed/Reflection.lean) · [Numeric register embedding](RegisterMachine/NumericEmbedding.lean)

**Scanning a unary decoder header.** Supply the packed machine, stop predicate and search fuel. `scan` records the stop, halt or exhausted-fuel state. A skip is used only after `clearPrefix` verifies that none of its intermediate states satisfy the stop predicate. A successful `fastSeek` supplies a trace; if the entry fails the stop predicate, `fastSeek_first` also proves the trace takes a first step. Use [UnaryLayout](RegisterMachine/Tape/DecoderFrame.lean) for the frame and [PackedDecoder](RegisterMachine/Tape/PackedDecoder.lean) to combine header checks with a single symbolic check per register and mode. The machine supplies register order, state maps, fuels and table checks. A [carry slide](Machine/Tape/CarrySlide.lean) needs just two window checks. [Packed header](Machine/Tape/PackedHeader.lean) · [Frame arithmetic](RegisterMachine/Tape/DecoderFrameArithmetic.lean)

**Normalizing zero-depth breaks.** Use `tree.safeNop false` to check that each zero-depth break occurs at an immediate left child. Under that condition, replacing it with a sibling jump preserves instruction lookup, including failed lookups. [Tree normalization](RegisterMachine/Tree/NormalizeNop.lean)

**Composing register runs.** For a tree-structured program, supply a transitive reachability relation and a rule for extending a halting run backwards. The execution lemmas compose exits from subtrees. For countdown and Cantor-unpairing loops, supply the invariant and the register updates made by each iteration. [Tree execution](RegisterMachine/Tree/Execution.lean) · [Loop invariants](RegisterMachine/LoopInvariant.lean)

**Native register-tree runs.** Use [NatExecution](RegisterMachine/Tree/NatExecution.lean) with your tree and fallback. A live exit gives a positive number of native steps once its target is resolved; a halt proves termination. Supply well-formedness for leaf and sequencing rules, closed depths for ordinary decrement, and site resolution for fused decrement. Use `NatExecution.transfer` or `copyTwo` with a frame and its read/write laws. For a different accumulator transition, `NatExecution.countdown` takes its iterator equations and a single body step. [Native loop examples](../.github/tests/RegisterMachine/NatTreeExecution.lean)

**Register runs in a model of PA.** For a finite native program, use the coded-step and reachability definability theorems and the register permutation law in [ModelReachability](RegisterMachine/ModelReachability.lean). The guarded-equation backend takes a caller-defined `RegisterLayout Reg` assigning distinct registers to algorithmic roles; finite model coding takes a caller-selected `Fin count`. For a compiled register DAG, supply its well-formedness and use the leaf and subtree execution rules in [ModelTree](RegisterMachine/ModelTree.lean). These rules compose model-coded runs at the resolved instruction targets.

**Unary register machines with explicit terminal transitions.** Use
[terminal rows](Machine/Binary/Terminal/Transition.lean) for the table alone.
[Execution](Machine/Binary/Terminal/Execution.lean) performs the final write and move.
[UnarySimulation](RegisterMachine/Tape/UnarySimulation.lean) works with Std alone.
For model-valued frames use [`UnaryLayout.stop`](RegisterMachine/Tape/UnaryModelSimulation.lean)
at the working-state boundary and [`reachable_definable`](RegisterMachine/Tape/UnaryDefinability.lean)
with a definability proof for each register read.
[FrameReading](RegisterMachine/Tape/DecoderFrameLaws.lean) proves the frame updates
once from local word laws for both native and model-valued tapes. [UnaryDecoder](RegisterMachine/Tape/UnaryDecoder.lean) takes the checked
window exits, instruction paths and tape layout. [BinaryHistory](Arithmetic/Model/BinaryHistory.lean)
interprets the run inside PA. [Progress](Arithmetic/Model/BinaryHistory/Progress.lean)
tracks positive steps and remaining trace lengths. Use
[ModelTransfer](RegisterMachine/ModelTransfer.lean) and [ModelReflection](RegisterMachine/ModelReflection.lean)
for register renaming, bypasses and startup segments.
`halts_of_standard_trace` reflects a halting register trace of standard
length back to native execution, even with a nonstandard trace code. The
[forward](RegisterMachine/Tape/UnaryDecoderArithmetic.lean) and
[reverse](RegisterMachine/Tape/UnaryDecoderReflection.lean) simulation proofs
connect the register program to the tape in that same model.
Given a native startup reaching a live frame, apply
[`internal_halts_iff_register`](RegisterMachine/Tape/UnaryBoot.lean) with the
hardware and site checks. Only the startup needs a standard length.

For a loop whose counter can be nonstandard, prove that each register is
definable in the parameters. [Register halting](Arithmetic/RegisterHalting.lean)
then gives a definable halting predicate at a fixed instruction. Use
[the Foundation adapter](Arithmetic/NativePA/RegisterHalting.lean) for induction
over an ordered arithmetic structure.

## From a calculus to a searching machine

1. **Define the objects and rules.** Reuse raw terms, one-hole contexts, filling, and folds for tree syntax. Work with token lists for prefix comparisons. Switch to Cantor words at an interface requiring a numerical code: repeated pairing can make even short words expensive to reduce. For guarded equations with your own capture type, give `GuardedPattern.DerivesUnder` a list of templates and an admissibility predicate on substitutions. The four-slot table specializes this to `DerivesFrom`, which guards the term at slot three. If an encoding renumbers the operators, give `Relabel.derives_iff` a tag permutation at each arity and a proof that it preserves the guard. [Terms and contexts](Rewriting.lean) · [Encoded matching](Rewriting/Encoded.lean) · [Cantor words](Encoding/Words/Cantor.lean) · [Generic guarded patterns](Rewriting/Encoded/GuardedPattern.lean) · [Four-slot derivations](Calculus/RelationEquations/Guarded/Signature.lean) · [Tag permutations](Calculus/RelationEquations/Guarded/Relabel.lean) · [Custom-rule example](../.github/tests/Calculus/GuardedRelabel.lean)
2. **Identify the chains accepted by your encoding.** For `encoded_chain_iff`, supply an injective encoding, reflexivity and transitivity of derivability, soundness of each encoded step, and completeness of encoded chains for derivations. You get equivalence between finite encoded reachability and derivability. If you only need soundness, use `encoded_chain_sound`. [Chain transport](Search/RewriteClosure.lean)
3. **Prove the trial decoder enumerates those steps.** Supply the initial and target words and the trial function. For `terminates_iff`, show that a trial rejects with zero or produces a valid step, every valid step can be encoded with any remaining tail, and the tail is bounded by the input. Zero has no outgoing step, the target is nonzero, and the initial word differs from the target. It identifies termination with reachability of the target. For a register implementation, look next at commands and register files in the compiler and the coded frames and program runs in arithmetic search. The concrete program still needs its own simulation. [Scheduler contract](Search/Scheduler.lean) · [Compiler](Compiler) · [Arithmetic search](Search/Arithmetic)

**Postfix formula rows.** `Postfix.run` takes separate value, unary-operation,
and binary-operation types. Binary operations consume `right :: left :: tail`
and push the result in left-to-right argument order. Underflow returns `none`.
`run_frame` preserves any additional stack suffix after a successful run;
`run_map` transports evaluation through supplied homomorphism laws. This allows
a symbolic row calculation to certify its interpretations without repeatedly
reducing large numerical codes. [Evaluator](Encoding/Postfix.lean) ·
[Operand-order and homomorphism consumer](../.github/tests/Encoding/Postfix.lean)

**Detachment and administrative headers.** `Detachment.Derived imp basis`
is generated by basis introduction and modus ponens. `Derived.sound` takes the
two corresponding semantic obligations; `.map` takes preservation of the basis
and implication constructor. `Safe imp seed proved` permits any finite number
of `imp seed` headers around a proved value. `Safe.mp` requires an injective
constructor, an atomic class disjoint from headers, atomic antecedents of proved
implications, and detachment for proved values. It does not declare every safe
header derivable. [Detachment](Calculus/Detachment.lean) ·
[Header consumer](../.github/tests/Calculus/Detachment.lean)

For the concrete binary coding convention, `BinaryImplication.atom a b` is
`2 * Cantor.pair b a`, and `imp a b` adds one. The module proves parity,
constructor injectivity, argument bounds, and a shape invariant. Its recursive
reading is `Holds relation (imp a b) ↔ 1 < b ∧ (Holds relation a → Holds relation b)`;
callers must establish the validity of their own rows under this guarded
semantics. It does not provide a set-theoretic interpretation
of `relation`. [Binary codes](Calculus/BinaryImplication.lean) ·
[Code and guard consumer](../.github/tests/Calculus/BinaryImplication.lean)

**Parity-tagged pairs.** [Square.Tags](Encoding/Pairing/Square/Tags.lean) supplies
even and odd codes with injectivity, disjointness and coordinate bounds. NF
uses the even tag for membership and the odd tag for equality; the underlying
codes are independent of that choice. [Consumer](../.github/tests/Encoding/SquareTags.lean)

**Algebra before logic.** [Operations](Calculus/Applicative/FirstOrder/Operations.lean)
and [QuotientReadback](Calculus/Applicative/FirstOrder/QuotientReadback.lean)
transport applicative data through a split quotient without importing a
first-order proof backend. The choice of rows and their interpretation
remain separate obligations. [Consumer](../.github/tests/Calculus/RowAlgebra.lean)

**Compiling a retained row system.** `Search.ProofCommands.Rows` takes numerical
row lists and a fixed length for rank-zero rows. Its source commands operate
on an ordinary list stack and four explicit state fields. `compile` takes
injectivity and nonzeroness of the implication constructor and turns each
`Rows.Derives` witness into a word that saves the old top and produces the
derived value above arbitrary incoming data. `compiled_detects` produces a
word that observes the goal in the cache immediately before a pop.
For soundness, `good_run` and `hit_sound` require a supplied invariant containing
zero, closed under headers and detachment, and valid for every retained row at
positive cache values. These theorems concern external finite source words;
they do not supply a fair scheduler, a physical simulation, or a theorem about
nonstandard proof codes. [Source commands](Search/ProofCommands.lean) ·
[Compiler consumer](../.github/tests/Search/ProofCommands.lean)

**Register inputs and consuming tests.** `Store.ofList fallback entries` reads register zero from the rightmost entry and uses the caller-selected `fallback` for missing registers; it supports arbitrary value types without a numeral or arithmetic instance. A longer list uses its rightmost `count` entries. `Store.toList` writes a finite register domain in the same order, and the roundtrip laws live with these conversions in [Store.FiniteList](Store/FiniteList.lean). The compiler's structured execution, determinism, allocation, path simulation, and normalization laws accept independent universes for register names and values. Arithmetic register macros state their natural-number requirements separately. `ifZeroElseDecrement r body` runs the body when the original value is zero. On a positive value it decrements the register and skips the body, including when the original value was one. [Branch proofs](Compiler/Commands.lean)

**Compiler costs.** Measure the source program, stored DAG, numbered decoder states, and final packed table separately with `CompilationSize.measure`. Collect checker CPU time and peak memory on the same artifacts. A proof of `Equivalent` compares executions. For example, the checked three-halt program grows from five structured nodes to seven under normalization. Control-word operations belong to `OpenTuring.Compiler.ControlWords`; compiler imports live under `OpenTuring.Compiler`. [Stage counts](Compiler/Costs.lean) · [Example](../.github/tests/Search/CompilationSize.lean)

**Reading encoded terms.** `readTreePrefix` returns the first term and the unused suffix. Use it for a rewrite dictionary, where suffix data is permitted. Keep the term or token list through comparisons and append. At a numeric boundary, use `encodeTokens_append`, `comparePrefix_encode`, or `readTreePrefix_complete` to reason about the encoded expression with an arbitrary remaining suffix. Use `decodeTree` for a whole encoded term. Its success theorem identifies the supplied code with the exact encoding of the returned term. [Term reader](Rewriting/Encoded/TermReader.lean) · [Dictionary verifier](Calculus/RelationEquations/RewriteVerifier.lean)

**Rows that share an instruction prefix.** Give `PrefixTree.build` the labelled instruction words and use `sufficientFuel` to cover the longest word and its terminal node. Edges follow the first occurrence of each key. Tails in a group keep their input order, and `lookup_build_sufficient` recovers all labels at the exact terminal word, including when that word is also a prefix. Use `PrefixTree.fold` when your consumer needs a different interpretation of terminals or forks. [Ordered prefix tree](Compiler/PrefixTree.lean) · [Lookup and fuel proofs](Compiler/PrefixTree/Properties.lean) · [Mixed-prefix example](../.github/tests/Search/PrefixTree.lean)

**Compiling ordered word alternatives.** `PrefixTree.compileWords` takes an emitter, a choice operation, and the input words. A terminal is an `Option.none` alternative in the same first-occurrence order as the next-token alternatives; a singleton word emits a straight line. The ordinary entry point computes `wordFuel` itself. `compileWordsWithin` accepts explicit fuel only with a proof that it covers every input word. The choice operation supplies the target selector semantics. [Word compiler](Compiler/PrefixTree/WordCompiler.lean)

**Compiling a selector.** Use `SelectorPolicy.compile` to emit keys and implement the terminal and dispatch operations. `SelectorPolicy.project` reuses the same traversal to retain the selector sources and terminal labels. A single arm needs no selector. A stream fork consumes input, and a dictionary fork uses the saved selector without consuming input. Use `SelectorPolicy.forPair` to enable that optimization for one ordered pair of keys. The dispatcher falls through to the last arm on an out-of-range choice. [Compiler policy](Compiler/SelectorPolicy.lean) · [Selector semantics](Compiler/SelectorTree.lean) · [Finite dispatch](Compiler/Dispatch.lean)

**Coded rewrite proofs.** In an IΣ₁ model, supply [CodedRewrite](Calculus/GuardedEquations/Search/Model/CodedRewrite.lean) with a finite four-slot equation table and a guard on the whole substitution. `Step` preserves context and reversal; `Derives` uses internal chains. Only the definability proofs require a Σ₁ guard. [Consumer](../.github/tests/Calculus/CodedRewrite.lean)

**Quotients of coded words.** Supply a [WordCongruence](Calculus/GuardedEquations/Search/Model/WordQuotient.lean)
by proving equivalence and stability under surrounding words. It constructs the full
and closed algebras and proves how to evaluate a template. The
[ordinary substitution instance](Calculus/GuardedEquations/Search/Model/TermQuotient.lean)
adds the particular rewrite and guard laws.

**Guarded equations with correlated captures.** Give `Dictionary.Coverage` a function from your word type to four raw terms. Prove that the first three slots jointly cover all triples, that every guarded term occurs in the fourth slot, and that the fourth slot is always guarded. The witnesses for the two coverage proofs may differ. For the library's ten equations, `proves_iff_derives` then identifies dictionary proofs with ordinary ground derivability. For your own rule list, import the [dictionary derivation module](Calculus/RelationEquations/Guarded/Dictionary/Derivation.lean). `ProvesFrom` keeps every substitution tied to one entry. `relabel_iff` transports rules, dictionary entries, and endpoints together through a tag permutation at each arity. For another context-closed equivalence on raw terms, `TermCongruence.termAlgebra` supplies the quotient algebra and its evaluation theorem. [Dictionary](Calculus/RelationEquations/Guarded/Dictionary.lean) · [Quotient algebra](Calculus/RelationEquations/Guarded/TermAlgebra.lean) · [Consumer](../.github/tests/Calculus/GuardedDictionary.lean)

**The three-command C_NEQ + G_B2 enumerator.** The [Interpreter](Calculus/CGB2/Interpreter.lean) owns universe-polymorphic `Command`, `Memory`, `EnumeratorState`, and the single decoder, command step, parser, and scheduler. An explicit `Operations Value` supplies equality, arithmetic, pairing, and formula constructors; execution itself assumes no arithmetic theory. `AxiomPrefix Value` is the caller-selected finite extension, and the empty prefix uses the same interpreter. Import [Native](Calculus/CGB2/Native.lean) for executable `nativeOperations` and numerical decoding laws, or [Internal.Operations](Calculus/CGB2/Internal/Operations.lean) for `arithmeticOperations A` and model-valued codecs without loading certificate verification or elimination. [FiniteExecution](Calculus/CGB2/FiniteExecution.lean) runs external finite command lists over any interpretation. Model-internal coded traces retain their model-valued lengths and use [BetaTraces](Arithmetic/BetaTraces.lean); they are not identified with external finite lists. The native unextended scheduler is `stepEnumerator nativeOperations ⟨[]⟩` from `initialState nativeOperations`. Native soundness and completeness remain separate imports: `BeforeAX.enumeratorHalts_iff_inconsistent BeforeAX.Reset.empty`, composed with `BeforeAX.Derives.empty_iff`, relates termination to a base derivation of code 1. Import [formula codes](Calculus/CGB2/Codes.lean) alone for Hilbert derivability. Use [CGB2Iso](ClassicalProof/CGB2Iso.lean) for the involution between the native and named operand orders. Pairing operations and their projection laws come from [Cantor](Encoding/Pairing/Cantor.lean).

**Fair search inside an arithmetic model.** Supply the coded state and word functions, definable normal and halt relations, and the totality, exact execution, and input encoding of one trial. With distinct seed and goal words, `terminates_of_trial_chain` turns an internal chain between their representatives into termination from the all-zero scheduler state. The chain length can be nonstandard. [Model scheduler](Search/ModelScheduler.lean)

**Reachable candidates and invariants.** Give `reaches_candidate` the definable reachability and invariant predicates on model codes, together with an invariant-preserving continuation for each reachable state. Every later candidate is reachable with an empty pending word. A halting-implied bound contradicts this reachability by `not_halting_of_advances`. [Reachability](Search/ReachableCandidates.lean) · [Consumer](../.github/tests/Search/ReachableCandidates.lean)

**Transport internally coded proof books.** Give `of_proves` a line checker and a definable target predicate preserved by each rule when the earlier lines already satisfy it. The proof ranges over all model-coded book lengths. Use `lift_standard` to realize standard witnesses for a Σ₁ proof predicate in PA models, and `pa_iff` to turn modelwise equivalence at a fixed numeral into a PA derivation. [Proof books](Calculus/ArithmeticProofBooks.lean) · [Consumer](../.github/tests/Calculus/ArithmeticProofBooks.lean)

For a seven-head calculus, supply the distinguished axioms, heads, guarded bundle, and formula constructors. The book API handles singleton proofs, generalization, modus ponens and changing presentations. Its PA instance interprets Foundation sequences using the same line-induction theorem. [Seven-head books](Calculus/SevenHead/Books/Basic.lean) · [Arithmetic instance](Calculus/SevenHead/Books/Arithmetic.lean)

[`OpenTuring.Arithmetic.Syntax`](Arithmetic/SigmaSyntax.lean) owns `ArithTerm` and `SigmaFormula`. Use `.value (V := Nat)` for ordinary evaluation and `.fold` to translate older syntax. [Internal evaluation](SetTheory/Arithmetic/SigmaEvaluation.lean) and [Foundation translation](Arithmetic/SigmaTranslation.lean) are separate imports.

**Checking an emitted formula.** Express the prefix as a list of push, implication and increment operations. Prove the symbolic result equals the intended formula and stack. The emitter correctness theorem gives the result for arbitrary incoming register values. The same word has an interpretation in models of PA. [Symbolic emitter](Calculus/CGB2/Emitter.lean) · [Arithmetic interpretation](Calculus/CGB2/Emitter/Arithmetic.lean)

**Reusing the CGB2 AX register program.** Supply a subtree for each AX token, check that your tree decodes to the standard word, and prove each token's effect. `parse_sound` composes those effects, including the final gate exit. `AxState`, `AxOps` and the block proofs accept values in any universe. Call `stepNormal ops` and `execute ops` directly; `natAxOps` supplies the natural-number realization. The interpreter imports tokenization and the structured [exit datatype](RegisterMachine/Tree/Exit.lean), without navigation proofs or mathlib. [Interpreter](Calculus/CGB2/AxiomProgram/Interpreter.lean) · [AX words and blocks](Calculus/CGB2/AxiomProgram/Blocks.lean) · [Nat execution](Calculus/CGB2/AxiomProgram/Nat.lean)

**Choosing physical registers.** [CGB2 Registers](Calculus/CGB2/Registers.lean) defines named logical roles and state fields. Supply a [Store.Placement](Store/Placement.lean) with an encoding and executable partial inverse into your own register domain. `assemble` preserves the caller's values at unassigned locations; its update laws cover both logical writes and frame writes. A complete placement can use `assembleTotal` without a default value. Register roles, physical registers and values have independent universes. [Nine](Calculus/CGB2/Registers/Nine.lean) supplies one verified layout on `Fin 9`.
[AX arithmetic](Calculus/CGB2/AxiomProgram/Arithmetic.lean) proves `execute_gate` in a PA model.
A different layout needs a placement proof and its physical instruction effects.

**Adding axioms to the CGB2 enumerator.** The same finite-prefix pipeline accepts `AxiomPrefix A` for ordinary natural numbers and arithmetic models. Axiom introduction uses membership in `entries`; stack operations compute their counts from its length. Completeness takes a `Reset` capability containing an executable word and its uniform save-and-clear law, allowing an earlier legitimate halt. `Reset.empty` proves that capability for the empty prefix directly. `Reset.ofSuffix` constructs it when the last two stack entries fail the MP0 comparison; it does not apply to an empty prefix. Other prefixes can provide their own proved operation. Supply the interpretation of the added axioms and a simulation of the program that emits them. For validity of the underlying gates in a ZF model, use the CGB2 semantics. [Before-AX completeness](Calculus/CGB2/BeforeAX/Completeness.lean) · [ZF gate-validity adapter](Calculus/CGB2/Semantics/ZF.lean)

**Named proofs and internal certificates.** To use ordinary models of a calculus
with named variables, start with [named semantics](Calculus/CGB2/Named/Semantics.lean)
and [completeness](Calculus/CGB2/Named/Completeness.lean). For a proof enumerator
running inside a model of PA, the [internal compiler](Calculus/CGB2/BeforeAX/Internal/Compiler.lean)
operates on that model’s coded proof words. Use the [standard certificate adapter](Calculus/CGB2/Certificates/Standard.lean)
when the witnesses are ordinary natural numbers.

The internal [finite-prefix definability layer](Calculus/CGB2/BeforeAX/Internal/Definability.lean)
accepts arithmetic carriers in any universe and functions of any finite input arity.
It can be imported without the compiler or scheduler. Stack insertion, trace predicates,
continuations and scheduler predicates use the shared finite-arity definability
operations; trace witnesses are quantified directly as finite tuples.

**A different Hilbert enumerator.** [Internal proof induction](Arithmetic/NativePA/Hilbert.lean)
takes an axiom predicate and constructors for implication and quantification.
Prove that a definable invariant holds for axioms and survives modus ponens
and generalization. The conclusion covers β-coded proofs of nonstandard length.
[CGB2 transposition](Calculus/CGB2/Transpose.lean) recodes formulas and labels
when pairs are transposed and the membership convention is reversed. It proves
injectivity and the constructor equations. [Relabel](Calculus/CGB2/Relabel.lean)
lets a label depend on both its original code and the translated formula
it names. Supply a definable naming function. Prove any required distinctness
of its outputs and check the target axioms separately.
[Distribution](Calculus/CGB2/Distribution.lean) derives A16 from the variant
that writes disjunction as `(p → a) → a` under the binder. It also proves
that invariance survives negation and implication. Use `guarded` to
generalize under a guard and `unguard` when the opposite case is available.
None of these lemmas assumes that different binders commute.

**Compiling into guarded hull rules.** For a predicate `P p` such as “some
word produces code `p`”, prove definability in PA. Both presentations use
zero, ordered A7, distribution, modus ponens and generalization. Supply
one of the following [rule sets](Calculus/GuardedHull/Transfer.lean).

- `GuardedHull.Rules P` accepts the bundled axiom when `a ≠ d` and `a ≠ h`.
- `GuardedHull.SplitRules P` accepts unconditional congruence, guarded
  vacuity and the guarded negative hull separately. Use `.toRules` to
  build the bundle. Neither presentation requires `d ≠ h`.

[Native schemes](Calculus/GuardedHull/Native.lean) compute on naturals.
[Standard](Calculus/GuardedHull/Standard.lean) identifies them with the
PA operations at `Nat`. For validity under a set interpretation, use
[`Valid.gate` or `Valid.bundled`](Calculus/GuardedHull/Semantics/Hull.lean).
Choose the transfer theorem by the proof you have.

- For a derivation of `p` from the [bundled schemes](Calculus/GuardedHull.lean),
  `GuardedHull.eliminate` gives `P p`.
- For an internal CGB2 refutation (`CInconsistentA`),
  [`GuardedHull.World.Embedding.refutation`](Calculus/GuardedHull/Refutation.lean)
  gives `P 1` directly. This route uses a marked interpretation. The
  [translation](Calculus/GuardedHull/Encoding.lean) sends source code 1 to
  falsity (code 2). The target keeps codes 1 and 2 distinct.

Both routes allow proofs of nonstandard length. For a different
translation, [CGB2.Fold](Calculus/CGB2/Fold.lean)
allows separate interpretations for the four constructors, small codes and
variable labels. [Substitution](Calculus/GuardedHull/Substitution.lean)
and [Support](Calculus/GuardedHull/Support.lean) prove the binding laws
for internally coded matrices with admitted binders.

For a compact ZF checker refutation, [`checker_to_cgb2`](Theory/ZF/ORear/CheckerToCGB2.lean)
produces the internal CGB2 premise in the same arithmetic model.

**Checking a register program.** [Tagged](RegisterMachine/Decoder/Tagged.lean)
checks numeric opcodes and successor slots for a given register and label
count. For packed banks, `Tagged.Layout` extracts the low-bit-first path, tag and two labels from caller-supplied field widths. Prove that every row decodes before constructing the total program.
Use [`Layout.encode?`](RegisterMachine/Decoder/TaggedChecked.lean) when constructing rows:
it rejects out-of-range fields and a successful result round-trips the instruction and low path bits.
Use [`checkImageSite`](RegisterMachine/Decoder/Image.lean) for interval checks
on raw instructions. `checkLiveSite_of_image` turns coverage of the full
index range into a theorem about the checked program.
The eight-register [layout](RegisterMachine/Blocks/Eight.lean) and
[patterns](RegisterMachine/Blocks/Patterns.lean) cover programs using a
Cantor stack, cursor and scratch registers. Label checks include both
branches. Supply the program and a proof of each local pattern.

For a biased read, [unpair_offset_block](RegisterMachine/Blocks/Cantor.lean) starts the inverse-pair loop at a supplied Cantor coordinate and advances it by the input cursor. Its zero-offset specialization handles ordinary reads.
[Cursor](Encoding/Pairing/Cursor.lean) bounds the resulting coordinate in
models of IΣ₁. [`move_double_block`](RegisterMachine/Blocks/Transfer.lean)
drains one register into two destinations; `move_block_to` transfers to one destination with an arbitrary zero-branch exit. For a destructive equality test,
supply the control labels to [`Comparison.run`](RegisterMachine/Blocks/Comparison.lean).
Use `runOn` for a different pair of operands, or `compare_block` for contiguous code.

Use [native walks](RegisterMachine/Blocks/NativeWalk.lean) for counted steps
without importing model arithmetic. To reuse model-level block proofs, use the
[native adapter](RegisterMachine/Blocks/Native.lean) or the
[arithmetic adapter](RegisterMachine/Blocks/Arithmetic.lean) for transport in PA.
Both instantiate [`Execution`](RegisterMachine/Blocks/Semantics.lean).
For a postfix formula sequence, supply its [operations](Calculus/GuardedHull/Emitter.lean),
start and end labels. [`sound_ops`](Calculus/GuardedHull/Emitter/Verification.lean)
derives its register effect from the checked code. A [comparison guard](Calculus/GuardedHull/Emitter/Guard.lean)
can then consume two entries on equality.

**Compiling a word and finding it.** [StackWords](Search/StackWords.lean)
separates local command effects from continuation preservation. Use
`Produces.map` for unary steps and `Produces.combine` for a binary step
that saves the first result above a sentinel. [StackTrials](Search/StackTrials.lean)
tracks depth in a model using a coded sequence, even at nonstandard lengths.

[FixedConsumption](Search/Coverage/FixedConsumption.lean) proves coverage
when a restart or growing command takes four Cantor projections and a
pop leaves at most the first tail. Supply well-founded induction or a
definable dispatch relation. [Stack](Search/Coverage/Stack.lean) derives
those transition laws from restart, emit and consume proofs. For a cursor
with a bias or variable field count, reuse the [projection bounds](Encoding/Pairing/Cursor.lean)
and prove coverage for that schedule separately.

**Compiling an internal natural deduction.** Use
[HilbertTarget.compile](ClassicalProof/Arithmetic/Internal/Hilbert.lean)
with a definable proof predicate and the rules in
[HilbertCombinators](ClassicalProof/Arithmetic/Internal/HilbertCombinators.lean).
Use `HilbertTarget.falsum` for a refutation from the empty context.
The default target checks CGB2 certificates. A custom target can use
`BindingRules.shifted` to retain the extra quantifier over the hull witness.
It needs membership vacuity, quantified congruence, and preservation of
vacuity under a binder. [Comparison](Calculus/CGB2/Comparison.lean)
transports membership comparisons between labels using the shifted hull.
Use `Comparison.project` to specialize a comparison at one site.
Use `Comparison.exclude` when closure supplies a stable predicate that
excludes every counterexample from the hull. The site and predicate can
be chosen independently.
[CommutingLogic.toLogic](Calculus/SevenHead/Generic/Logic.lean) derives
the vacuity rule for systems with unrestricted exchange.

When a compiler needs a proof of falsity (code
two) from the checker's code one, use
[`inconsistent_iff_proves_falsum`](Theory/ZF/ORear/Internal/RefutationCodes.lean).
The forward direction uses the ZF interpretation and the compiler back to CGB2.

**O’Rear’s numerical Hilbert calculus.** Start with [Codes](Calculus/ORear/Codes.lean)
for the raw axiom schemes and derivability, or [Decode](Calculus/ORear/Decode.lean)
for their interpretation. The first coordinate in `cantorPair x y` is the second
in `Cantor.pair y x`. Use `cantorPair_eq` to cross that boundary.
[Equiconsistency](Theory/ZF/ORear/Equiconsistency.lean) transports refutations
between the named CGB2 calculus and O’Rear’s presentation in both directions.
Use `nativeInconsistent_iff_zfInconsistent` for the interpreter’s operand order.
[StandardSoundness](Theory/ZF/ORear/StandardSoundness.lean) separately interprets
the named calculus in the standard cumulative hierarchy.
[`witnessHullFor`](SetTheory/Hulls/Witness.lean) closes a hull under a set of requests for each witness.
`witnessHull` specializes those requests to all subsets of the witness.

For nonstandard proofs, [Refutation](Theory/ZF/ORear/Internal/Refutation.lean)
relates the PA sentence to a model-internal proof certificate.
[ZFToCGB2](Theory/ZF/ORear/Internal/ZFToCGB2.lean) and
[StagesAndHull](Theory/ZF/ORear/Internal/StagesAndHull.lean) give the two
internal translations. For the unextended interpreter use
[Reset.empty](Calculus/CGB2/BeforeAX/Internal/Empty.lean) with `halts_of_cProof`.
The [stack invariant](Calculus/CGB2/BeforeAX/Internal/Soundness.lean) supplies
the converse step. Induction on a coded run needs definability of the proof predicate.

**Arithmetic in a coded proof.** Use [arithmetic terms](ClassicalProof/Arithmetic/Terms.lean)
for named variables, the `freeFor` predicate and substitution, and [semantics](ClassicalProof/Arithmetic/Syntax.lean)
to evaluate a formula in a supplied `PAStructure`. Elementary laws and the selected
`FormulaInduction` family are independent capabilities. The lightweight
[transport module](ClassicalProof/Arithmetic/Transport.lean) transfers these capabilities
and formula evaluation to the nominal carrier `PAM M`. Import
[full PA models](ClassicalProof/Arithmetic/Models.lean) for the ordered arithmetic,
division, pairing, and sequence-coding development. This module also proves
`pam_models_PA` and `betaA_pam_eq`, so nominal β-code extension and concatenation
reuse the first-order PA proofs. The
[model bridge](ClassicalProof/Arithmetic/Internal/ModelBridge.lean)
re-exports that dictionary and adds the numeral and pairing identities. For programs acting on proof codes,
[register arithmetic](RegisterMachine/ModelArithmetic.lean) specializes the ordinary
register-machine instructions to finite register and label types.

For arithmetic derivations import [Hilbert](ClassicalProof/Arithmetic/Hilbert.lean).
[Completeness](ClassicalProof/Arithmetic/Completeness.lean) converts validity in all
PA models to a Hilbert proof. [PairingTerms](ClassicalProof/Arithmetic/PairingTerms.lean)
represents nested pairing with fresh variables instead of expanding numeral codes.

`PATerm.rename` and `PAFormula.rename` own variable renaming in the syntax layer.
Term evaluation commutes with any renaming; formula satisfaction commutes with
an injective renaming in any `PAStructure`, without arithmetic laws or induction.
For arithmetic-model recursion on codes, [tree algebras](ClassicalProof/Arithmetic/Internal/TreeRecursion/Algebra.lean)
separate the definable node shapes and child selectors from leaf, unary and binary
operations. `TreeAlgebra.toSpec` constructs the common trace-recursion proof,
including lookup monotonicity, determinism and definability. The auxiliary argument
can change at each child. The six-tag named-formula adapter uses this one constructor
for occurrence, free occurrence, bound occurrence and fresh-variable bounds; its
laws apply to all codes in a `PAModel`, including nonstandard codes and zero-tag
payloads. Import the algebra module independently of the named-formula adapter.

The [Foundation definability bridge](Arithmetic/NativePA/Definability.lean) accepts
predicates and function graphs of any finite arity through `definable_raw` and
`function_raw`; these conversions require an `ORingStructure`, without a PA-model
assumption. Function conversion moves the output from the final coordinate to
Foundation's initial coordinate in one general permutation proof.

For Cantor pairing in a PA model, [`NativePA.Pairing.raw_cantor`](Arithmetic/NativePA/Pairing.lean)
accounts for the opposite argument orders of the two representations.
It identifies `(mPair (wrap b) (wrap a)).raw` with `OpenTuring.Internal.cantor a b`.

## From a sentence to conditional independence

1. **Choose the statement and its semantics.** Use the membership language for first-order equality and membership. The binary history compiler describes runs in a membership structure. The standard-model execution theorems identify those histories with actual machine runs. When only the closed sentence is needed, import its formula module directly. [Membership logic](Logic/Membership.lean) · [History compiler](Logic/BinaryHistoryFormula.lean) · [Standard binary history](SetTheory/StandardBinaryHistory.lean)
2. **Interpret arithmetic if the proof calls for it.** Supply an `Interp` with a marker, domain, and templates for equality, order, constants, and operation graphs. If numbers occupy a proper subset of the target, give a projection on domain representatives and a `DomainReads` proof. In particular every output admitted by an operation graph on valid inputs must represent the correct value. Then `eval_Jx_onDomain` transports formula evaluation. For a reading on the whole target, use `Reads` and `eval_Jx`. [Interpretation semantics](Arithmetic/Interpretation/DomainSemantics.lean) · [Out-of-domain witness check](../.github/tests/Arithmetic/Interpretation.lean)
   If the proof needs an effective arithmetic theory built from a target theory, `Companion.theory` takes the interpretation and a Δ₁ presentation of the target. Use `theory_admits` for ordinary proofs, `models_translated` for truth in a model, and `refutation` to translate even nonstandard refutations back into the target. The last step needs the interpretation laws and a proof that a marker exists. For membership models satisfying ZF without Foundation, `WellFoundedReader.reads` supplies the arithmetic reading in their well-founded part. [Companion](Arithmetic/Interpretation/Companion.lean) · [Semantics](Arithmetic/Interpretation/CompanionSemantics.lean) · [Internal refutations](Arithmetic/Interpretation/CompanionTransport.lean) · [Well-founded reader](SetTheory/Omega/WellFoundedReader.lean)
3. **Supply the implication about this machine.** In an arithmetic model satisfying the stated hypotheses, `models_consistency_of_refutation_implies` takes an implication from an internal proof of falsity to an event, plus a proof that the event is absent. It yields truth of the theory's consistency sentence in that model. For unprovability, `unprovable_of_consistency_transfer` takes a transfer from the proposed claim to a proof of consistency in the arithmetic theory, under its consistency and strength assumptions. These are separate obligations. Choose the theory-specific interpretation, event, and direction of transfer required by your final statement. [Generic refutation theorems](Logic/Refutation.lean) · [Generic consistency transfer](Logic/Membership/ExtensionModels.lean) · [I3 named models](Theory/I3/NamedModels.lean) · [arithmetic soundness](Theory/I3/ArithmeticSoundness.lean)

Use [padded proof steps](Arithmetic/Interpretation/PaddedStep.lean) to
translate an internally padded axiom from a derived marker translation or a
padded target axiom. The padding length need not be standard. Ordinary ZF
companion consistency now rules out a hypothetical refutation by running
the [checker compiler at ℕ](Theory/ZF/Independence/Theory/CheckerConsistency.lean);
the [set-language soundness route](Theory/ZF/Independence/Theory/Consistency.lean)
remains available. This does not replace the separate nonstandard
refutation and absorption arguments.

For a proof search using the seven-head checker, [the proof compiler](Theory/ZF/ORear/SevenHead/Compiler.lean)
translates a checked refutation into O’Rear natural deduction in the same PA model.
Use [the CGB2 translation](Theory/ZF/ORear/Internal/ZFToCGB2.lean) if your
search accepts that calculus. You still need a proof that the search reaches
a halt on the compiled input.

For the reverse trip from PA execution to set-coded history, use
[history_of_interpreted_run](Theory/ZF/InterpretedHistory.lean) on Foundation’s
internal ω. For a different interpretation, provide an [OmegaPresentation](SetTheory/Arithmetic/OmegaPresentation.lean)
to [history_of_sigma1](SetTheory/Arithmetic/InterpretedRun.lean). The
[projection](Arithmetic/Model/BinaryHistory/Projection.lean) finds the last
active configuration and its missing row without requiring a unique halt site.

## Choosing set-theory assumptions

| What the proof needs | What to import and supply |
| --- | --- |
| Pair, union, or a subset defined with parameters | In the membership calculus, an ordinary `ZFModel E` supplies `operations` and `pureSchemas`. A proof about an abstract relation can take `Operations E`, `Separation E P`, or `Replacement E P` directly. [Membership interface](SetTheory/Membership/Context.lean) · [Ordinary ZF adapter](Theory/ZF/Adapters/Membership.lean) · [ZF client](../.github/tests/SetTheory/ZFRank.lean) |
| Take the internally well-founded part of a model | `ZFWithoutFoundationWithTransitiveSupersets` includes Power Set and the stated schemas. `InternallyWellFoundedSet` tests the subset objects available in the model. External well-foundedness or standard natural numbers require their own hypotheses. [Well-founded part](SetTheory/GateModel/WellFounded.lean) |
| Construct a rank at an internal ordinal | Use `ZFModel.rank_exists` in ordinary ZF or `SquareContext.rank_exists` for a recovered square. Both use `Membership.rank_exists_of_successor`: supply membership operations, pure Separation and Replacement, and minima for internal subsets of the successor. For a single update, `allPowers_exists` only needs operations and pure Replacement. [Construction](SetTheory/Membership/RankExistence.lean) · [Ordinary ZF client](../.github/tests/SetTheory/ZFRank.lean) · [Square client](../.github/tests/SetTheory/SquareRankHierarchy.lean) |
| Add an order or class embedding | Choose which predicates may occur in the schemas. Use `PureBinary E` for membership with set parameters, `Expanded.Binary E G` to admit the binary predicate or function graph `G`, or pass a restricted class. `ModelWithSchemas` keeps that decision separate from the base theory. For a named ZFC base with full expanded schemas, use `ModelWithSchemas (ZFCModel E) E (Expanded.Binary E G)` explicitly. [Schema examples](../.github/tests/Logic/SchemaLanguages.lean) |
| Supply a membership model | `SentenceTheory.Models` evaluates closed scoped formulas with finite assignments, including on an empty carrier. `SentenceTheory.SentenceStructure` bundles this reading. `Theory.AssignmentValid` is the separate universal-assignment notion for raw, possibly open formulas; on an empty carrier it is vacuous. `Theory.NonemptyModel` bundles a nonempty carrier with this raw validity. The two readings agree for closed theories when a nonempty carrier is supplied. [Sentence models](Logic/Membership/SentenceTheory.lean) · [Nonempty raw models](Logic/Membership/TheorySemantics.lean) · [Higher-universe I₃ client](../.github/tests/Theory/I3ModelUniverse.lean) |
| Use Choice or dependent choice | Supply `ChoiceFunctions E` explicitly to obtain a well-order from a `SquareContext`. `SetContextWithChoice` records that additional capability by name. The Foundation-language `pointedSentence` expresses dependent choice for an ω-sequence with a specified start. The set-length class-recursion proof uses a well-order of the bounding set. [Well-ordering](SetTheory/Order/WellOrdering.lean) · [Pointed ω-DC](SetTheory/Choice/DependentChoice.lean) · [Class recursion](SetTheory/Choice/ClassRecursion.lean) |
| Choose a base theory for I₃ or I₀ | `OpenTuring.Theory.I3.Membership.withI3 base` adjoins the standalone I₃ sentence in the membership calculus. `ZFI3Model` and `ZFCI3Model` are named presentations. `OpenTuring.Theory.I0.Foundation.withI0 base` adjoins the proper-ultrapower sentence in Foundation, with `zfI0` and `zfcI0` as specializations. The optional adapters below express each extension in the other backend. Additional choice sentences belong in the base theory in its own language. The published machine consistency transfers use their stated ZFC theories. [I₃ model equivalence](Theory/I3/Model.lean) · [I₀ extension](Theory/I0/Extension.lean) · [ZF preset](Theory/I0/ZF.lean) · [ZFC preset](Theory/I0/ZFC.lean) |

A `SquareContext` can construct ranks at internal ordinals. A well-order of the individual set suffices for its initial ordinal, and well-orders on the bounding stages suffice for bounded class recursion. Ordinary ZF also supports recursion from a definable selector for the next output. [Choice-free square client](../.github/tests/SetTheory/SquareRankHierarchy.lean) See the [assumption guide](Assumptions.md) for the precise hypotheses, Lean axiom dependencies and I₀ calibration.

`OpenTuring.Logic.AxiomSet` is a predicate on caller-selected syntax. `AxiomSet.extend base extra` forms its union, `adjoin base sentence` adds one sentence, and `map translate axioms` takes the image under a supplied translation. Membership derivation-inclusion lemmas and `Theory.assignmentValid_extend_iff` operate on this neutral union. They apply again when the base is itself an extension. The mapping operation alone supplies no semantic or proof-preservation theorem. [Axiom sets](Logic/AxiomSet.lean) · [Membership extension laws](Logic/Membership/Extensions.lean)

Individual set axioms and the Separation and Replacement constructors belong to `OpenTuring.SetTheory.Axioms`. Import its [scope proofs](SetTheory/Axioms/Scope.lean) or [semantics](SetTheory/Axioms/Semantics.lean) separately. [`Theory.ZF.Axioms`](Theory/ZF/Axioms.lean) selects those ingredients for the named ZF predicate. A custom theory selects its own subset and schema language. For membership completeness and Henkin quotient models, provide `Theory.EqualityDerivations`: derivations of reflexivity, symmetry, transitivity, and membership congruence. `of_axioms` constructs this evidence when the four sentences are literal axioms; `mono` transports it to an extension. [Neutral set axioms](SetTheory/Axioms.lean) · [Equality evidence](Logic/Membership/EqualityDerivations.lean) · [Completeness contract](Logic/Completeness.lean)

**Pure NF and an independent Cantorian component.**
[`Theory.NF`](Theory/NF/README.md) uses the shared de Bruijn membership syntax.
Stratification assigns integer labels to free variables and separately chooses
each bound variable's label. `SetAxiom` selects extensionality and universally
closed, scope-checked stratified comprehension. `Axiom` adds the calculus's
logical equality sentences. `setModel_iff_assignmentValid` identifies a
supplied `SetModel E` with a nonempty model of precisely that axiom predicate.
Its axiom and semantic modules import no Cantorian definitions or CS sentence.
[Axioms](Theory/NF/Axioms.lean) · [Semantics](Theory/NF/Semantics.lean) ·
[NF-only consumer](../.github/tests/Theory/NF.lean)

For the pure 22-clause presentation, use
[CoreConsequences](Theory/NF/FiniteAxioms/CoreConsequences.lean) for semantic
consequence or [CoreCompleteness](Theory/NF/FiniteAxioms/CoreCompleteness.lean)
for external derivation preservation. Neither requires a CS model.
`Signature.ofCore` fills the unused slots of the common numerical encoding
without requiring an interpretation of the extra clauses. External
completeness is not a compiler for proofs inside a nonstandard model.
[Pure finite consumer](../.github/tests/Theory/NFFiniteCoreCompleteness.lean)

[NFU relation graphs](Theory/NFU/RelationGraph.lean) reuse
[stratified formulas](SetTheory/Membership/StratifiedFormulas/Graphs.lean) and
[graph syntax](SetTheory/Membership/StratifiedFormulas/Types.lean), not an NF model.
[Independent consumer](../.github/tests/Theory/NFURelationGraph.lean)

The finite-cardinal development constructs the least internal natural-class
set and proves finite-subset closure, removal, injection comparison, and
finite-family maxima. Cardinal operations are actual set graphs, including
typed Cantor diagonalization and singleton/powerset exchange. A three-tag
internal descent proves `SetModel.universal_not_finite`; the resulting
universe injection supplies a homogeneous pair and the total-function chart.
`SetModel.extensionalChart_exists` has only the pure-NF model as a premise.
Its representation contract concerns internally coded total graphs, and its
induction arguments retain explicit stratified-definability witnesses.
[Finite cardinals](Theory/NF/FiniteCardinal.lean) ·
[Infinity](Theory/NF/Infinity.lean) ·
[Chart](Theory/NF/FiniteCardinal/Chart.lean) ·
[Unconditional consumer](../.github/tests/Theory/NFInfinity.lean)

[`Theory.NF.ArithmeticReading`](Theory/NF/ArithmeticReading.lean) compiles each
closed bounded-arithmetic sentence into a fixed closed membership sentence.
Its syntax quantifies the canonical empty set, zero cardinal, and natural
domain; explicit graph formulas define successor, addition, and multiplication.
`arithmeticSentence_eval` proves its reading in the constructed internal PA
model, including nonstandard numbers. The generic scope and semantic compiler
lives under `Logic.Membership.ArithmeticTranslation` and accepts supplied
operation templates. `NF.SigmaOneSound` separately states standard truth for
derivable translations of sentences certified by the positive syntactic
`IsSigmaOne` grammar. The grammar is a sufficient Σ₁ criterion, not a
normalizer; the soundness condition is an explicit hypothesis, not a theorem
asserting that NF or any extension is sound.
[Consumer](../.github/tests/Theory/NFArithmeticReading.lean) ·
[Exact axiom audit](../.github/tests/Integration/NFArithmeticReadingAssumptions.lean)

[`SetTheory.Cantorian`](SetTheory/Cantorian/README.md) independently defines
singleton images, Cantorian sets, and strongly Cantorian sets. Its full CS
sentence says every Cantorian set is strongly Cantorian, without a
well-orderability restriction. Cantorianity requires an internal bijection;
strong Cantorianity requires the singleton map's internal graph.
`eval_axiomSentence` proves the exact reading. `withAxiom base` adjoins the
sentence to any membership theory using `AxiomSet.adjoin`.
[Generic consumer](../.github/tests/SetTheory/Cantorian.lean)

The pure-NF [`Graphs`](Theory/NF/Graphs.lean) and
[`Cantorian`](Theory/NF/Cantorian.lean) clients construct inverse graphs and
singleton images by stratified comprehension, and prove strong Cantorianity
implies Cantorianity. The optional [`NF.CantorianSets`](Theory/NF/CantorianSets.lean)
module composes NF with CS and proves `csModel_iff_assignmentValid`. This
separation supports NF-only clients and Cantorian clients of other base
theories. No module here asserts model existence or supplies an independence
result by itself. [Assumptions](Assumptions.md#pure-nf-and-full-cantorian-sets)

The following APIs accept an arbitrary base in their selected backend. Names in this table are relative to `OpenTuring.Theory`. The optional [`Logic.Membership.Foundation.Extensions`](Logic/Membership/Foundation/Extensions.lean) module also provides `adjoinFoundation` and `adjoinMembership` for any sentence, using scope-preserving translations. Its model equivalences require a nonempty Foundation membership structure and state what is adjoined; consistency and interpretations between theories remain separate proof obligations. Leaving AC out of an axiom set asserts neither its negation nor consistency.

| Added principle | Membership-calculus base | Foundation set-theory base |
| --- | --- | --- |
| I₃ | [`I3.Membership.withI3`](Theory/I3/Extension.lean) | [`I3.Foundation.withI3`](Theory/I3/Foundation.lean), optional backend adapter |
| I₀ | [`I0.Membership.withI0`](Theory/I0/Membership.lean), optional backend adapter | [`I0.Foundation.withI0`](Theory/I0/Extension.lean) |
| Berkeley | [`Berkeley.Membership.withBerkeley`](Theory/Berkeley/Extension.lean) | [`Berkeley.Foundation.withBerkeley`](Theory/Berkeley/Foundation.lean), optional backend adapter |

**Adding your own axiom to NF.** Use pure [NF semantics](Theory/NF/Semantics.lean)
as the base and adjoin a closed membership sentence with
[`AxiomSet.adjoin`](Logic/Membership/Extensions.lean). The
[pure NF](../.github/tests/Theory/NF.lean),
[NF + Cantorian Sets](../.github/tests/Theory/NFCS.lean), and
[NF + Quine atom](../.github/tests/Theory/NFQuineAtom.lean)
consumers exercise three independent imports. The last example proves what
the added sentence means; it does not assert that the extension has a model
or that it shares the NF+CS finite presentation.

**Named theory imports**

| Theory | Sentence or axiom predicate | Theory package | Calibration |
| --- | --- | --- | --- |
| ZF | [Neutral axioms and schemas](SetTheory/Axioms.lean), [named selection](Theory/ZF/Axioms.lean) | [Generic extension by a sentence](Logic/Membership/ExtensionModels.lean) | [Foundation proof equivalence](Theory/ZF/Foundation/Models/ProofEquivalence.lean) |
| NF | [Stratification and scoped comprehension](Theory/NF/Axioms.lean) | [Exact pure-NF model interface](Theory/NF/Semantics.lean) | Evaluation equivalence and set constructions without CS assumptions. |
| NF+CS | [Independent full CS sentence](SetTheory/Cantorian/Sentence.lean) adjoined to NF | [Optional composition](Theory/NF/CantorianSets.lean) | Exact model equivalence; arithmetic and proof-search calibration remain separate. |
| I₃ | [Coded elementary embedding sentence](Theory/I3/Sentence.lean) | [Arbitrary membership base](Theory/I3/Extension.lean), [ZF](Theory/I3/ZF.lean), [ZFC](Theory/I3/ZFC.lean) | [Model characterization](Theory/I3/Model.lean) |
| I₀ | [Proper-ultrapower sentence in Foundation](Theory/I0/Axiom.lean) | [Arbitrary base](Theory/I0/Extension.lean) · [ZF](Theory/I0/ZF.lean) · [ZFC](Theory/I0/ZFC.lean) | [Proper-ultrapower model characterization](Theory/I0/ProperUltrapower.lean) |
| Berkeley | [Set-coded self-embedding sentence](Theory/Berkeley/Sentence.lean) | [Arbitrary membership base](Theory/Berkeley/Extension.lean), [ZF](Theory/Berkeley/ZF.lean) | [Graph equivalence](Theory/Berkeley/GraphEquivalence.lean) |

For an arbitrary base, `OpenTuring.SetTheory.Choice.Membership.withPointedDC` adjoins the translated `pointedDCAxiom`, and `Choice.Foundation.withPointedDC` adjoins the Foundation `pointedSentence`. The membership adapter decomposes satisfaction of the extension over an arbitrary membership relation. Calibration to the semantic `PointedDC` predicate in either backend assumes a nonempty Foundation model of Z. The named `zfPointedDCI3` and `zfPointedDCI0` packages combine that choice sentence with their stated ZF and large-cardinal presets. The I₀ iteration development uses this same sentence and `PointedDC` predicate. [Membership DC](SetTheory/Choice/Membership.lean) · [Foundation DC](SetTheory/Choice/PointedSentence.lean) · [I₃ package](Theory/I3/Pointed.lean) · [I₀ package](Theory/I0/Pointed.lean)

`SetGraphEmbedding` uses an internal function graph, source and target sets, and truth tables for the model’s coded syntax. `ClassGraphEmbedding` uses separate source and target predicates together with an external graph relation and preservation of each ordinary first-order formula. A restriction requires image closure and an elementarity proof on the smaller carriers. I₃ gives a set graph witness via `Witness.setGraph`. For any such I₃ witness in a ZF model, `Witness.preserves_finite_formula` calibrates every fixed external formula of type `LocalFormula arity`. Its model carrier may be in any universe; no separate `Nonempty` argument is required because the witness supplies the seed. The relation algebra specializes this syntax to three variables. The I₃ sentence quantifies over internally coded syntax, including in nonstandard models. [Set graphs](SetTheory/Embeddings/SetGraph.lean) · [Class graphs](SetTheory/Embeddings/ClassGraph.lean) · [Finite syntax calibration](Theory/I3/FiniteSyntax.lean)

The two equational forward interpretations share `choiceSetup_of_countable_model`. Its input is an enumerated ZFC + I₃ model. The expansion supplies an amenable order, minima on definable classes, expanded schemas, and the rank-embedding data used in both proofs. [Choice-sensitive setup](Theory/I3/ChoiceSetup.lean)

**Berkeley extensions.** `OpenTuring.Theory.Berkeley.Membership.withBerkeley base` adjoins the standalone sentence to a supplied membership theory; `zfBerkeley` is the explicit ZF preset. `Berkeley.Membership.models_withBerkeley_iff` reads the extension over membership carriers in any universe. Use `sigmaReading.Represents` and `sigmaReading.Sound` with the chosen theory for arithmetic statements. [Extension](Theory/Berkeley/Extension.lean) · [ZF preset](Theory/Berkeley/ZF.lean) · [Semantics](Theory/Berkeley/AxiomSemantics.lean) · [Arithmetic reading](Logic/Membership/SigmaReading.lean)

For a machine whose extra axiom describes graphs, prove that its emitted formula has the [self-coded graph meaning](SetTheory/Graphs/SelfCodeSyntax.lean). For a closed sentence, `extensionConsistent_iff_of_graph` then gives equiconsistency with ZF plus the Berkeley axiom. Its proof uses the [Berkeley equivalence](Theory/Berkeley/GraphEquivalence.lean) and [generic extension-consistency transport](Logic/Membership/ExtensionModels.lean). For a CGB2 proof using the gate axiom, [gate semantics](Calculus/CGB2/Semantics/GateHullEquivalence.lean) relates its validity to the hull, and [the direct ZF theorem](SetTheory/GateModel/DirectZF.lean) identifies the additional finite axioms that suffice to recover ZF.

**Arithmetic inside the same set model.** The total omega interpretation maps each set outside the model’s omega to zero. Use `kaxS_iff` to relate its translation of a closed arithmetic sentence to truth in that model’s arithmetic. [Total interpretation](SetTheory/Omega/TotalInterpretation.lean)

For a different representation, `Membership.ArithmeticReading S` takes a caller-defined `Assignment V E` type and an internal evaluation on those assignments. The carrier and assignment types have independent universe parameters. `ArithmeticReading.ofDomain` specializes this to functions `Nat → {x : V // domain E x}`; supplying the structure directly permits other assignment representations. `Represents` compares the chosen internal evaluation with a closed membership formula, and `Sound` relates represented derivable sentences to the standard semantics. The interface itself chooses no omega object or set-theory axioms. [Arithmetic-reading contract](Logic/Membership/ArithmeticSoundness.lean)

## Arithmetic clocks and proof transfer

| Task | Smallest relevant component |
| --- | --- |
| Construct the binary history sentence | [Syntax](Arithmetic/Model/BinaryHistory/Syntax.lean) gives `haltingHistoryAt`, `sigma1Halts` and `haltsWithin`. [Complexity](Arithmetic/Model/BinaryHistory/Complexity.lean) proves that each belongs to a positive Σ₁ grammar with bounded universal quantification. |
| Interpret that sentence | [BinaryHistory](Arithmetic/Model/BinaryHistory.lean) proves the PA interpretation and standard truth theorem. [BetaTraces](Arithmetic/BetaTraces.lean) works with arbitrary coded edges. |
| Cut or compare coded runs | [Trace segments](Arithmetic/BetaTraces/Segments.lean) rebase suffixes at model-valued offsets. `uncons` removes the first edge. For deterministic steps, `advance` bounds a segment against a trace ending at an absorbing state. The relation itself need not be definable. |
| Encode arithmetic data | [Division](Arithmetic/Model/PA/Division.lean), [pairing](Arithmetic/Model/PA/Pairing.lean), [finite tuples](Arithmetic/Model/PA/Tuples.lean) and [Gödel β](Arithmetic/Model/PA/Coding.lean) are separate imports. Tuple projections and round trips require no register program. For an externally finite stack prefix over an arbitrary model value, use [Packing](Arithmetic/Model/PA/Packing.lean): `packListC` folds `pairC` in stack order and `pa_packListC_map_defined` permits definable entries and exterior of any common finite arity. |
| Use ordinary algebraic notation on a PA model | [OrderedCarrier](Arithmetic/Model/PA/OrderedCarrier.lean) is a nominal view with the existing model's addition, multiplication, order and truncated subtraction. Its ordered semiring instances are proved from PA. [OrderedInduction](Arithmetic/Model/PA/OrderedInduction.lean) still requires arithmetic definability; the view does not allow induction on arbitrary external predicates. |
| Synchronize an internally coded epoch schedule | [Cantor bounds](Arithmetic/Model/PA/CantorBounds.lean) and [model epoch synchronization](Search/Arithmetic/CantorEpochs.lean) apply to arbitrary model-valued indices and words. `synchronize_beta` takes the residual bound/exhaustion laws and the actual bounded beta recurrence. [FinitePropagation](Arithmetic/Model/FinitePropagation.lean) propagates an arithmetically definable property backward along a model-finite sequence. |
| Reuse a tape code | [Bits](Encoding/Bits.lean) provides the least-significant-bit-first encoding, append, head, tail and length bounds. [Tape encoding](Machine/Tape/Encoding.lean) connects the tape representations. |
| Use a packed clock | [Clock](Arithmetic/Clock.lean) and [standard replay](Arithmetic/StandardReplay.lean) use the `OpenTuring.Arithmetic.Machine` namespace. |

For predicates and functions in any mathlib first-order language, import
[finite definability](FirstOrder/Definability.lean). `FiniteDefinable L A` takes a
predicate on `Fin n → A`; `FiniteDefinableFunction L A` takes a function with
the same arbitrary finite input arity and puts its output in the final graph
variable. Both permit finite tuples of parameters. Boolean operations,
quantification, reindexing and simultaneous composition share one implementation
for every arity, including zero. Neither definition assumes an arithmetic
theory or an inhabited carrier. The
[consumer example](../.github/tests/Logic/FiniteDefinability.lean) checks
zero, three and four arguments, composition, and independent universes.

Import [finite-list closure](FirstOrder/Definability/FiniteLists.lean) to quantify
over a finite list. [Arithmetic definability](Arithmetic/Model/Definability.lean)
adds the term realization adapter for the arithmetic language.
[Model register reachability](RegisterMachine/ModelReachability.lean) adds the
PA and coding results for internally finite register runs.

[PA sequence splicing](Arithmetic/Model/PA/Sequences.lean) joins a bounded prefix
to a bounded sequence at a supplied offset. Its hypotheses state the ordering
of the offset and the agreement required if the endpoints overlap. The codes,
lengths and offset are elements of the arithmetic model. Register reachability,
[beta traces](Arithmetic/BetaTraces.lean), and internal proof-word concatenation
use this same splicing theorem.

For a packed machine, `haltsFromDef_nat` identifies the arithmetic sentence with a native run from the supplied configuration to a state outside the working range. `haltsDef` specializes the start to the blank tape. Target width and row radix come from the machine format. The same theorem checks nonblank runs with three and twelve target bits. [Packed clock](Arithmetic/Clock.lean) · [Two-width example](../.github/tests/Arithmetic/PackedClock.lean)

For another deterministic system or observation, supply Σ₁ formulas for one step, initial codes and observed codes. A `CodedTransition.Reading` identifies their meanings in the arithmetic model. To relate this to a native run, give an encoding, one-step preservation, coverage of initial codes and a reading of the observation on encoded states. `NativeCoding.reaches_iff` derives the standard reachability equivalence from these local facts. `InternalTrace.Chain` ranges over model-coded sequences of model-valued length. `StandardRun` replays a native prefix of ordinary natural-number length, including in a nonstandard model. [Coded transitions](Arithmetic/CodedTransition.lean) · [Internal traces](Arithmetic/InternalTrace.lean) · [Standard replay](Arithmetic/StandardReplay.lean)

Choose the proof-transfer contract by what the next stage consumes.

| Required result | Contract and example |
| --- | --- |
| Truth of a translated sentence in an interpreted model | `SemanticPreservation`. A direct first-order interpretation gives a truth equivalence in each model. [Direct translation](FirstOrder/DirectTranslation.lean) |
| Existence of an ordinary derivation | `DerivationPreservation`. For ZF, source-to-Foundation uses completeness. The reverse direction translates the proof and removes universal closure. [External proof equivalence](Theory/ZF/Foundation/Models/ProofEquivalence.lean) |
| A machine can transform a given proof code | `ProofCompiler` carries computable sentence and proof maps with their preservation theorem. `ProofCompiler.bySearch` constructs the proof map from executable code checks and ordinary derivation preservation. Compilers compose. [Contracts](Logic/ProofTransfer.lean) · [Search construction](Logic/ProofTransfer/Search.lean) |
| The transformation works at arbitrary codes inside arithmetic | `InternalCorrectness` also requires agreement on numerals and preservation for the selected internal maps and proof predicates. Internal interpretation transport has separate obligations for axiom and existence steps. [Internal transport](Arithmetic/Interpretation/Transport.lean) |

Import `Logic.ProofTransfer.Search` when source proof codes have an executable decoder to their unique conclusions and target proofs have an executable Boolean checker. `ProofCompiler.bySearch` takes those functions, their correctness and computability proofs, a computable sentence translation, and ordinary derivation preservation. It searches target proof codes in increasing order; preservation proves termination on valid inputs, and rejected source codes return zero. The result is a total computable map on standard natural numbers. It carries no complexity bound and does not establish `InternalCorrectness`. The separate import needs no Foundation arithmetic or named theory. [Search construction](Logic/ProofTransfer/Search.lean) · [Executable consumer](../.github/tests/Logic/ProofCompilerSearch.lean)

For an ordinary interpretation, give `DirectTemplates Host Guest` the guest symbols’ definitions in the host. Prove `WellDefinedIn` once and transport the obligations to stronger host theories with `mono`. To compose two interpretations, prove that the outer host derives the translations of the intermediate axioms. `comp_translate_iff` then identifies truth of the composed translation with truth under successive translations. [Templates](FirstOrder/DirectTranslation/Templates.lean) · [Model reading and composition](FirstOrder/DirectTranslation/Composition.lean)

For arithmetic with several representatives per number, use `DomainReads`. Its operation laws check every admitted output. An injective projection gives `faithfulEquiv`; a setoid whose equivalence agrees with equality of projected values gives `quotientEquiv`. For a direct interpretation of arithmetic, `domainReads_of_direct` constructs this reading from its domain and graph laws. Ordinary syntax and semantics have lightweight imports. Add `StandardSyntax` for the exact quotation theorem `quote_Jx`. [Domain semantics](Arithmetic/Interpretation/DomainSemantics.lean) · [Direct adapter](Arithmetic/Interpretation/DirectReading.lean) · [Ordinary syntax](Arithmetic/Interpretation/OrdinarySyntax.lean)

[OmegaDomain](Arithmetic/OmegaDomain.lean) chooses an internal omega and its carrier.
Import [OmegaStructure](Arithmetic/OmegaStructure.lean) for arithmetic operations on that carrier.

For the guarded arithmetic model of ordinary ZF, import `Arithmetic.OmegaZF` and use `GuardedArithmeticModel.ofZF` with `OmegaDomain.ofModel`. For another base, provide `GuardedArithmeticBase` operations and an internal omega object, then supply the expanded schemas through `ModelWithSchemas`. `guarded_sigma_equiv` transports assignments between the guarded and Foundation readings. [Guarded ZF client](../.github/tests/Arithmetic/GuardedZFArithmetic.lean) · [Comparison](SetTheory/Arithmetic/OmegaAgreement.lean)

For translation *inside* arithmetic, the coded term and formula constructors take handlers for the symbols of an effective source signature. Supply their local scope laws to translate typed inputs. For proof transport in a PA model, give `SequentMap` a definable sequent image and its structural laws, then prove the axiom and two quantifier cases in `IntroRules`. `SequentMap.derivation` handles the remaining inference rules, including cut and shift, for internal proof codes. Use the typed `SequentMap.transport` with Foundation sequents and derivations. [Typed arithmetic entry points](Arithmetic/Interpretation/Typed.lean) · [Generic coded translation](Arithmetic/Interpretation/CodedValidity.lean) · [Typed sequent transport](Logic/ProofTransfer/SequentMap/Typed.lean) · [Set-language consumer](../.github/tests/Logic/SequentMap.lean)

For a cut-free proof over the empty theory with a quantifier-free conclusion,
use [`cutFree_qf_induction`](FirstOrder/InternalPropositional/Proofs.lean).
Give a definable predicate on sequent codes and prove closure under identity,
truth, conjunction, disjunction, weakening and shift. Atomic replacement uses
target derivability as its predicate. [Boolean soundness](FirstOrder/InternalBooleanEvaluation/Soundness.lean)
instead finds a true formula in the source sequent.

The [Foundation semantic adapter](Logic/Membership/Foundation/Semantics/FromSource.lean)
fixes assignments. The [ZF derivation adapter](Theory/ZF/Foundation/Models/ProofEquivalence.lean)
uses universal closure and completeness. For a theory with a Δ₁ definition,
`EffectivePresentation.ofDeltaOne` reuses its Σ₁ half.

For proof search, give an `EffectivePresentation` with a Σ₁ enumeration correct on standard sentence codes. If you already have a Δ₁ certificate checker, use [CertifiedPresentation](Arithmetic/Presentation/Certified.lean) directly. The [arithmetic companion](Arithmetic/Interpretation/Companion.lean) uses proofs of translated sentences as certificates. Both paths share the same Craig padding and model equivalence. `original_le_padded` and `padded_le_original` replace axioms by proofs using Foundation's strong-cut proof composition; `padded_derives_iff` and `derives_iff` give the resulting ordinary derivability equivalences. This transfer is syntactic. The presentation does not itself supply executable proof-code validation and decoding. Once those functions and a target checker are provided and linked to the derivations, `ProofCompiler.bySearch` constructs a standard-code compiler. Correctness at nonstandard proof codes remains a separate `InternalCorrectness` obligation. Inside an IΣ₁ model, the formula-level certificate and padded-axiom lemmas remain available under their own hypotheses. [Effective presentations](Arithmetic/Presentation/Effective.lean) · [Craig padding](Arithmetic/Presentation/CraigPadding.lean) · [Search construction](Logic/ProofTransfer/Search.lean)

## Specialist components

[StageTrace](SetTheory/Rank/StageTrace.lean) builds rank-stage traces from represented graphs and proves their correctness over ZF. [EvenOrdinal](SetTheory/Rank/EvenOrdinal.lean) gives evenness for successor-closed ordinals over Zermelo set theory.

- [Restricted implication](Calculus/SevenHead/Generic/RestrictedImplication.lean)
  derives the unrestricted rule `rho8All` from a guarded row, modus ponens,
  reflexivity and bounds on both children. A code translation need not preserve the guard.
- [Internal logical recursion](FirstOrder/InternalLogicalRecursion.lean) extends a
  Σ₁ atomic graph to coded formulas over IΣ₁. The caller proves well-formedness
  before using `formula_neg`, and supplies its own scope and shift laws.
- [Tagged induction](SetTheory/Membership/TaggedInduction.lean) applies to a least
  family of sets when the intersections with the induction property are represented.
- [The bounded orbit theorem](SetTheory/Recursion/FoundationOrbit.lean) iterates a definable
  map over the model’s own ω in ZF. Give a closed carrier, membership preservation
  on it and a rising first step; no rank encoding is required.
- [Queue fairness](Search/QueueFairness.lean) reduces scheduler termination to
  bounded queue transitions and termination at a target empty queue. Each
  scheduler keeps its own stopping rule.
  [Guarded epochs](Search/GuardedEpoch.lean) specialize this to an advancing
  index: supply a sound guard, a uniformly successful epoch and the native
  halt and advance proofs. The payload may change between epochs.
- [Arithmetic formula builders](Arithmetic/Model/FormulaBuilders.lean) and
  [positive Σ₁ syntax](Arithmetic/Model/SigmaOne.lean) are independent of machines.
- [Boolean reflection](ClassicalProof/Propositional.lean) checks propositional skeletons.
  For recursion on internal formula codes, supply the operations and their definability
  proofs to [FormulaAlgebra](ClassicalProof/Arithmetic/Internal/FormulaStep.lean).
  `toSpec` derives the recursive graph, totality and determinism. Use `eval_imp`,
  `eval_all` and the atomic equations to reason about its value. [GroupedFormulaStep](ClassicalProof/Arithmetic/Internal/GroupedFormulaStep.lean) preserves a caller’s exact step relation when labels are grouped, after proving agreement for each recursive lookup. Capture-sensitive substitution handles binder shadowing separately.
- [Renaming laws](ClassicalProof/Arithmetic/Internal/RenamingLaws.lean) give congruence and composition on the variable support of formulas and coded lists, independently of the consuming theory.

[CGB2 code arithmetic](ClassicalProof/Arithmetic/Internal/CGB2Code.lean) covers offset-four constructors, projection bounds, and tag cases in a PA model. Each consumer interprets codes 0–3 and the recursive state separately from six-tag formula recursion.
- O’Rear’s internal ZF compiler separates [Hilbert traces](Theory/ZF/ORear/Internal/ZFTrace.lean),
  [formula translation](Theory/ZF/ORear/Internal/FormulaTranslation.lean),
  [quantifier rules](Theory/ZF/ORear/Internal/QuantifierRules.lean) and the
  [context compiler](Theory/ZF/ORear/Internal/CompileToZF.lean).

| If you need to… | Look here |
| --- | --- |
| Work with deduction in the membership language, or translate Foundation theories | [`Logic/Membership`](Logic/Membership.lean) provides the syntax and deduction relation. [Completeness](Logic/Completeness.lean) additionally takes closed axioms and `Theory.EqualityDerivations`. [`FirstOrder/DirectTranslation`](FirstOrder/DirectTranslation.lean) takes Foundation languages, theories with equality, a domain, and relation and function interpretations. |
| Replace first-order operations by relation graphs | [`FirstOrder/Relationalization/Theory`](FirstOrder/Relationalization/Theory.lean) adds operation totality and uniqueness, translates formulas, and recovers source structures. The output is the leading relation argument. An ordered [finite symbol table](FirstOrder/FiniteSymbolTable.lean) provides enumeration and encoding independently of arithmetic recognition. Import [`FiniteSymbolTable.Arithmetic`](FirstOrder/FiniteSymbolTable/Arithmetic.lean) for the separate `FiniteSymbolTable.Recognition` evidence and `languageRecognition` when constructing an effective Foundation language. [Consumer](../.github/tests/Logic/Relationalization.lean) |
| Express a computation *inside* arithmetic | [Internal traces](Arithmetic/InternalTrace.lean), [internal configurations](Arithmetic/InternalConfiguration.lean), and [Σ-formula translation](Arithmetic/SigmaTranslation.lean). For a definable graph with one output per input, use [DefinesTotalFunctionIn](Arithmetic/Definability/FunctionalGraph.lean). Model-valued encodings live under `OpenTuring.Encoding.Pairing`, `OpenTuring.Encoding.Lists`, and `OpenTuring.Encoding.Histories`. For pairing and encoded lists, see [pairing graphs](Encoding/Pairing/CantorGraph.lean) and [list decoder graphs](Encoding/Lists/DecoderGraphs.lean). |
| Iterate or compose Foundation `Seq` histories | Give `Iteration.exists` a Σ₁-definable transition, an initial value, and a model-valued length. Use `appendedSequence_exists` to join two internally coded sequences. [Sequence iteration](Arithmetic/SequenceIteration.lean) · [Sequence append](Arithmetic/SequenceAppend.lean) |
| Encode commands for a proof search | Use `packModelCommand` to pair a command with a continuation and `packetWithTail` to replace that continuation. `CounterExpr inputs` supplies one syntax with inputs indexed by `Fin inputs`. Native syntax and evaluation import only Cantor pairing; the arithmetic adapter adds model evaluation and graphs. The `.tagged radix tag left right` constructor takes its radix explicitly. `TaggedExpressions.expressionCodes radix` specializes this shared syntax to the four formula-constructor tags; `modelCodes radix` gives their model interpretation. [Native counter syntax](Search/CounterExpressions.lean) · [Arithmetic graphs and model evaluation](Search/Arithmetic/CounterExpressions.lean) · [Command packets](Calculus/CommandPackets.lean) · [Queues](Calculus/CommandQueues.lean) · [Tagged expressions](Calculus/TaggedExpressions.lean) |
| Translate a Foundation Σ₁ formula into explicit syntax and interpret it in a ZF model | `compileSigma` requires a syntactic Σ₁ witness, and `compileSigma_correct` proves the translation and `compileSigma_internal_eval` gives its relational interpretation in the model’s natural numbers. [Compiler](Arithmetic/SigmaTranslation.lean) · [Internal evaluation](SetTheory/Arithmetic/SigmaReading.lean) · [Consumer](../.github/tests/SetTheory/SigmaReading.lean) |
| Apply a function to every entry of a vector inside an arithmetic model | Give `CodedVector.map` the Σ₁ graph defining the function on one entry. Its length and append theorems work for nonstandard vector lengths. A pointwise involution gives an involution on vectors. [Coded vectors](Arithmetic/CodedVector.lean) · [Successor example](../.github/tests/Arithmetic/CodedVector.lean) |
| Interpret an equation calculus in an algebra | [Equation syntax and models](Calculus/RelationEquations.lean), [guarded derivations](Calculus/RelationEquations/Guarded/Ground.lean), and [relation algebra and representation](RelationAlgebra). |
| Recover a named ZFC model from generic relation data | [ActiveSets](SetTheory/Classes/ActiveSets.lean) provides generic recovery; import [RecoveredZFC](Theory/ZF/Adapters/RecoveredZFC.lean) when you need the named `recovered_zfc` theorem. |
| Work in a named ZF model | Import a [named adapter](Theory/ZF/Adapters) directly when passing Foundation membership or ZF/ZFC schema capabilities to generic set operations. See the [typed adapter examples](../.github/tests/SetTheory/ZFAdapters.lean). |
| Relate a native proof search to Foundation provability | For a seven-head calculus with a parameter-free Σ₁ presentation of its provability predicate, `IntLogic.effective_refutation_iff` identifies its contradiction code with a Foundation refutation in every PA model. When its binary constructor stores fields in the other order, use the transposition equations to translate its codes. [Effective theory](Calculus/SevenHead/Internal/Tait/EffectiveTheory.lean) · [Code transposition](Calculus/TaggedExpressions/Transpose.lean) |
| Give an effective theory a decidable axiom predicate | Supply a Σ₁ enumeration of sentence codes in the target language. `enumeratedTheory` includes a bounded witness in the padding of each admitted axiom. [Enumerated theories](Arithmetic/Presentation/EnumeratedTheory.lean) |
| Recover a model or verify an interpretation used in a calibration proof | [Ground](Calibration/Ground) for canonical terms and quotients, [Interpretation](Calibration/Interpretation) for translation and certificates, [Truth](Calibration/Truth) for coded truth and proof validity, and [Filters](Calibration/Filters) for filter coding and model recovery. |
| Use different equations or a different selection condition in the calibration theory | Give `FilterTheoryConfig` a selection sentence and an ordered equation list. `graphTheoryFor` and `arithmeticTheoryFor` use that same configuration. `precedingFilterTheory` supplies the existing equations and filter condition. [Filter theory](Calibration/Filters/FilterTheory.lean) · [Certificates](Calibration/Interpretation/Certificates.lean) · [Consumer](../.github/tests/Theory/CalibrationTheory.lean) |
| Construct sets or models used in a semantic proof | [Graphs](SetTheory/Graphs) for coded functions and updates, [Omega](SetTheory/Omega) for internal arithmetic, and [Recursion](SetTheory/Recursion) for iteration. Further constructions include [classes](SetTheory/Classes), [ranks](SetTheory/Rank), [hulls](SetTheory/Hulls), and [forcing](SetTheory/Forcing). |
| Bound witnesses in a Foundation model of ZF | [FoundationCollection](SetTheory/Rank/FoundationCollection.lean) proves cumulative hierarchy coverage and bounded collection. [PowerHull](SetTheory/PowerHull.lean) constructs transitive containers closed under powersets. [FoundationStageFamilies](SetTheory/Rank/FoundationStageFamilies.lean) identifies represented stages with cumulative levels. |
| Check finite type games and arity inside a Foundation model | [TypeTower](SetTheory/Classes/TypeTower.lean) and [TypeBasis](SetTheory/Classes/TypeBasis.lean) build internally finite back-and-forth layers. [ArityPromotion](SetTheory/Classes/ArityPromotion.lean) promotes preservation using definable pair projections. [StageFinite](SetTheory/Rank/StageFinite.lean) supplies pairing for nontrivial rank embeddings. |
| Interpret an internal back-and-forth game with custom positions | Supply a definable reading of each position, monotonicity under extension, an atomic base layer and a predecessor operation. [InternalGame](SetTheory/Classes/InternalGame.lean) constructs the layers using pointed dependent choice and proves preservation for model-coded formulas. |
| Translate forcing for an expanded membership formula | Supply membership, refinement and a condition-indexed edge relation, plus formulas for the last two evaluated with the extra predicate empty. [ForcingTranslation](SetTheory/Forcing/ForcingTranslation.lean) proves scope and evaluation without Choice or coverage. The [ZFC adapter](SetTheory/Forcing/ZFC.lean) separately proves coverage definability for the amenable order construction. [Consumer example](../.github/tests/SetTheory/ForcingTranslation.lean) |
| Pass to a generic extension of a countable ZF model | Give the ground set of conditions, its reflexive and transitive refinement relation, and a greatest condition. `ground_generic_exists` produces a filter through a chosen condition. `generic_extension_zf` builds the name quotient as a model of ZF. `check_arithmetic_iff` preserves every arithmetic sentence across the extension, including sentences evaluated on nonstandard naturals. [Elementary lifts](SetTheory/Forcing/ElementaryLift.lean) extend ground self-embeddings that send the generic filter into itself. [Generic filters](SetTheory/Forcing/GroundGeneric.lean) · [Extension theorem](SetTheory/Forcing/Extension.lean) · [Arithmetic for a transitive submodel](SetTheory/Omega/TransitiveSubtype.lean) · [Consumer example](../.github/tests/SetTheory/ForcingExtension.lean) |
| Find the assumptions of a particular proof family | For ZF start at [axioms](Theory/ZF/Axioms.lean), [generic extension consistency](Logic/Membership/ExtensionModels.lean), or [soundness](Logic/Membership/Soundness.lean). For I3 start at the [axiom](Theory/I3/Extension.lean), [model](Theory/I3/Model.lean), or [arithmetic soundness](Theory/I3/ArithmeticSoundness.lean). |
| Use the proper-ultrapower formulation of I₀ | Import [`OpenTuring.Theory.I0.Axiom`](Theory/I0/Axiom.lean) for the closed Foundation sentence `OpenTuring.Theory.I0.properUltrapowerSentence`. [`OpenTuring.Theory.I0.Extension`](Theory/I0/Extension.lean) provides `I0.Foundation.withI0 base`; [`OpenTuring.Theory.I0.Membership`](Theory/I0/Membership.lean) provides `I0.Membership.withI0 base` in the membership calculus. The separate [`ZF`](Theory/I0/ZF.lean) and [`ZFC`](Theory/I0/ZFC.lean) modules define the explicit `zfI0` and `zfcI0` presets. |
| Share I₀ data between ordinary and iterated ultrapowers | [UltrapowerData](Theory/I0/UltrapowerData.lean) supplies the common representative type and formula readings. [WitnessData](Theory/I0/WitnessData.lean) defines the six witness parameters. Neither needs an extra ZF assumption on the inner class. [Consumer](../.github/tests/Theory/I0UltrapowerData.lean) [ClassMapCore](Theory/I0/ClassMapCore.lean) shares the chosen class map without loading its elementarity proof. [PeakReserve](Theory/I0/Iteration/InverseReflection/PeakReserve.lean) shares the transfer used by the two reflection arguments. |
| Analyze an ultrapower witness | [Ordinal action](Theory/I0/OrdinalAction.lean) identifies the fixed natural numbers and moved critical point. [Critical orbit](Theory/I0/CriticalOrbit.lean) codes the strictly increasing orbit over the model's internal ω. [Successor-height reduction](Theory/I0/Forward.lean) gives an ambient rank-and-choice model in the successor-height case. |
| Transfer consistency from ZFC + I₀ to the rank-and-choice theory | Import [the consistency transfer](Theory/I0/Iteration/Consistency.lean) for `OpenTuring.Theory.I0.Iteration.rank_choice_consistency_of_i0`. The limit-height construction iterates the proper witness over the model’s internal natural numbers, identifies the collapsed first limit with a relative constructible class, and adjoins the diagonal restriction while preserving pointed dependent choice. [Consumer](../.github/tests/Theory/I0RelativeConsistency.lean) |
| Carry arithmetic unprovability back to ZFC + I₀ | For an arithmetic event `φ`, [`rankChoice_proves_negation`](Theory/I0/ArithmeticConsequences.lean) transports a proof excluding `φ` to the rank theory. A proof that the rank theory cannot exclude `φ` then gives unprovability in ZFC + I₀. For semantic arguments, [`exists_i0_model_preserving_arithmetic`](Theory/I0/Reverse.lean) takes a countable model of the rank theory and returns a ZFC + I₀ model agreeing on every arithmetic sentence. |
| Transfer the arithmetic of a countable rank-and-choice model to ZFC + I₀ | Import [the reverse model transfer](Theory/I0/Reverse.lean) for `exists_i0_model_preserving_arithmetic`. The construction recovers a proper witness from the normalized rank restriction. Where a rank lacks the required history choice, an inverse-limit generic through a master condition supplies it. A final history collapse adds Choice while preserving the witness and every interpreted arithmetic sentence. [Consumer](../.github/tests/Theory/I0Reverse.lean) |
| Normalize the measure of a proper ultrapower witness | [Normalized measure](Theory/I0/NormalizedMeasure.lean) derives a measure at the lower restriction and proves that its collapse gives the same embedding. [Covered restrictions](Theory/I0/CoveredRestriction.lean) constructs internal graphs on every set enumerated by the carrier in its relative constructible class. |
| Normalize a coded rank self-embedding | [Least rank and seed](Theory/I0/ReverseRank.lean) finds a successor-closed least base and its lower graph. [Critical point](Theory/I0/ReverseCritical.lean) locates the first moved ordinal. [Cofinality](Theory/I0/ReverseCofinality.lean) proves its internal critical orbit is cofinal at the least base. [Rank-derived measure](Theory/I0/ReverseMeasure.lean) builds the corresponding ultrafilter on constructible subsets. [Bounded selection](Theory/I0/ReverseSelection.lean) selects constructible representatives for relations bounded by the carrier. [Ordinal covers](Theory/I0/ReverseCoveredSelection.lean) extend this to definable existential relations when the carrier covers every nonempty set. [Carrier comparisons](Theory/I0/ReverseCarrierEvents.lean) read membership and constant-value equality for preimage representatives modulo the rank-derived measure. |
| Interpret rank embeddings and dependent choice | [Rank and choice theory](SetTheory/Rank/FoundationRankChoice.lean) combines pointed dependent choice with an internally elementary rank self-embedding. At a double-successor rank, [`exists_moved_superset_of_rank_embedding`](SetTheory/Rank/MovedSuperset.lean) supplies a moved set containing the base level. Use [directed families](SetTheory/Choice/DirectedFamilies.lean) when the source gives the equivalent directed-family axiom. [Arithmetic unprovability](SetTheory/Rank/FoundationIncompleteness.lean) applies Gödel II once a consistent effective companion, arithmetic proof transport, and calibration have been established. |
| Carry choice or an I₀ witness into a larger model | For nested transitive classes, use `subclass_preservesSubsets_iff` to express agreement at the carrier. Given charts for pairs and finite tuples and an ordinal cover of each nonempty set, `pointed_of_preserved_carrier` transports dependent choice. For a history collapse, `exists_collapse_model` takes a ground witness and dense decisions for subsets of the lower rank and produces a ZFC + I₀ model with the same arithmetic. [Class inclusion](SetTheory/Classes/Subclass.lean) · [Dependent choice](SetTheory/Choice/EndEmbedding.lean) · [History collapse](Theory/I0/HistoryCollapse.lean) |

## Names, scopes, and semantic carriers

`OpenTuring.Logic.Expanded` separates external name symbols from the points of a
model. `Formula Name` is syntax; `eval E G names formula env` takes an explicit
`names : Name → Point`. The two types may live in independent universes. Renaming,
substitution, and name mapping preserve that separation. `Binary E G` is the
specific semantic class of formulas with arbitrary parameters from the model,
using the identity valuation. It does not restrict the general syntax interface.
[Syntax and evaluation](Logic/Expanded.lean) · [Name transport](Logic/NameMap.lean) ·
[Independent consumer](../.github/tests/Logic/ExpandedNames.lean)

The checked template operation `Expanded.applyTemplate` takes a membership
`ScopedFormula arity` and `Fin arity → ScopedArgument Name scope`, and returns
`ScopedExpression Name scope`. The source arity and target scope are independent;
a variable argument contains a `Fin scope`, while named parameters consume no
variable slots. Arguments are indexed by binder level, with finite index reversal
into de Bruijn slots. Zero arity and repeated target arguments are supported.

`Expanded.instantiateTemplate` is the raw operation for syntax-building clients
that already manage their own scope proofs. It accepts ordinary `Argument Name`
values, so its target scope is a separate theorem premise. Arithmetic and
configuration builders use that operation explicitly. Both paths use the same
substitution implementation and avoid arithmetic or set-model imports.
[Template operations](Logic/ExpandedTemplates.lean) ·
[Checked and raw consumers](../.github/tests/Logic/ExpandedNames.lean) ·
[Arithmetic builders](Arithmetic/SetTemplates.lean)

`ClassRelation`, `SquareRepresentation`, `SquareContext`, and `squareContext`
accept universe-polymorphic carriers. The square has independent universes for
algebra labels and points. Its constructor stores membership operations and the admitted schema class.
Inhabitation follows from the empty-set operation; Choice is added through the
separate capability adapter. Generic definability, set operations, orders and
graph restriction retain those independent carrier universes.
[Model adapter](SetTheory/Square/FromClassModel.lean) ·
[Universe consumer](../.github/tests/SetTheory/ClassModelUniverses.lean)

### Shared set-theory components

Membership subset laws, internal well-orders and graph-restriction laws take an
arbitrary relation. They can be imported without a square representation or a
named set theory. Only antisymmetry and uniqueness require extensionality.
`Membership.Pairing.pair` and `Membership.Unions.union` are the computational
owners; a square context uses `N.operations.pairs.pair` and
`N.operations.unionSet.union` directly.
[Membership capabilities](SetTheory/Membership/Context.lean) ·
[Graph restriction laws](SetTheory/Membership/GraphRestriction.lean) ·
[Internal ordinals](SetTheory/Membership/Ordinal.lean) ·
[Minimal consumer](../.github/tests/SetTheory/MembershipGraphLaws.lean)

`PureBinary.restrictDomain` adds an internal-domain parameter to a definable
relation. `graph_of_definable` and `DefinableOn` require uniqueness only on the
requested domain. `Replacement.onDomain` exposes the same interface for an
arbitrary admitted language when the caller supplies closure under domain
restriction. It does not assume that every schema family has this closure.
[Definable graphs](SetTheory/Membership/DefinableGraphs.lean) ·
[Relation with unconstrained off-domain outputs](../.github/tests/SetTheory/LocalDefinableGraphs.lean)

The set-coded formula syntax, words, argument tuples, satisfaction tables,
prefixes, constructors and relativization have one owner,
`OpenTuring.SetTheory.Coding.FormulaWords`. Import the component needed, such as
[`Coding.FormulaWords`](SetTheory/Coding/FormulaWords.lean),
[`Coding.SetSatisfaction`](SetTheory/Coding/SetSatisfaction.lean), or
[`Coding.TruthRelativization`](SetTheory/Coding/TruthRelativization.lean).
The common word and satisfaction constructions, and both external-formula
encoders, use Z. The relativization and arbitrary internal-word append
constructions state their ZF assumptions. `encode_finite_formula` uses the common
Foundation formula encoder through the finite-fragment translation; it is
available from [`Coding.FiniteFormulaEncoding`](SetTheory/Coding/FiniteFormulaEncoding.lean).
Decoding a graph that preserves satisfaction is a separate import,
[`Coding.DecodedElementarity`](SetTheory/Coding/DecodedElementarity.lean).
Ordinary natural-ordinal facts belong to
[`Omega.NaturalBounds`](SetTheory/Omega/NaturalBounds.lean), sequence concatenation
to [`Recursion.FoundationSequenceConcat`](SetTheory/Recursion/FoundationSequenceConcat.lean),
and reference-rebasing formula-word append to
[`Coding.FormulaWordAppend`](SetTheory/Coding/FormulaWordAppend.lean).

Assignment-code laws in [`Coding.AssignmentCode`](SetTheory/Coding/AssignmentCode.lean)
take an arbitrary membership relation and explicit operation capabilities.
[`Coding.FoundationOperations`](SetTheory/Coding/FoundationOperations.lean) builds
those capabilities from a native Foundation model of Z. Elementary set and
ordinal laws live under `Coding.SetElementarity` in
[`Coding.ElementarySets`](SetTheory/Coding/ElementarySets.lean) and
[`Coding.ElementaryOrdinals`](SetTheory/Coding/ElementaryOrdinals.lean), also over Z.
The ordinal formula and its evaluation theorem need only `SetStructure`:
[`Coding.OrdinalFormula`](SetTheory/Coding/OrdinalFormula.lean).
The relation-parametric finite-fragment elementarity and domain-restriction
operations belong to
[`FirstOrder.MembershipElementarity`](FirstOrder/MembershipElementarity.lean).

Relative constructibility has one semantic predicate and one stage hierarchy in
[`Classes.RelativeConstructibleSemantics`](SetTheory/Classes/RelativeConstructibleSemantics.lean)
and [`Classes.RelativeConstructibleStages`](SetTheory/Classes/RelativeConstructibleStages.lean).
The finite membership language uses the proved syntax conversion in
[`Classes.FiniteConstructibleSubsets`](SetTheory/Classes/FiniteConstructibleSubsets.lean).
Stage movement and transitive-class comparisons use those same definitions;
there is no second coded-stage predicate to identify through bridge lemmas.
These Foundation-based hierarchy constructions state ZF assumptions explicitly.

The same hierarchy has one carrier, `Classes.ConstructiblePoint X`, and one
model construction, `Classes.class_zf X`. The distinguished point naming the
base set is `Classes.basePoint X`. Import
[`RelativeConstructibleFormulas`](SetTheory/Classes/RelativeConstructibleFormulas.lean)
for the carrier and its transitive-class structure, or
[`RelativeConstructibleModel`](SetTheory/Classes/RelativeConstructibleModel.lean)
for the model theorem. The ordinary and finite membership syntaxes use this
same carrier. Finite formulas reach the ordinary reflection and witness-bound
theorems through `MembershipFragment.toFormula` and `toFormula_eval`, so they do
not need another model or reflection construction. The
[`reflection component`](SetTheory/Classes/RelativeConstructibleReflection.lean)
also exposes monotone least-growth bounds and reflection at a stage closed
under those bounds. These statements assume ZF and do not assume AC or DC.

[`MembershipClosed`](SetTheory/Classes/MembershipClosed.lean) alone gives subtype subset and transitivity transport. [`TransitiveClass`](SetTheory/Classes/TransitiveClass.lean) supplies this capability and adds empty-set, successor, numeral, power-set and omega laws under their individual hypotheses. The Foundation hierarchy uses `V : Type`. The relation-based membership interface supports higher universes. [Minimal consumer](../.github/tests/SetTheory/MembershipClosed.lean)

`Rank.RankMapLaws` records membership, subset, empty-set and power-set
preservation. Its `identity_of_finite` theorem takes a definable fixed-point
predicate and its agreement with the map. Both the binary-formula and coded-truth
adapters use this induction, while keeping their distinct truth representations.
[Finite rank rigidity](SetTheory/Rank/FiniteRigidity.lean)

### Supported objects and bounded truth

[`Actions.FiniteSupports`](SetTheory/Actions/FiniteSupports.lean) takes a
definable family of predicates indexed by an internally finite represented
set. If each predicate has a finite support, `finite_support_union` constructs
one internally finite common support by internal finite-set induction. It
does not require an externally finite index list or a preselected family of
supports.

The [supported tower](SetTheory/Supported/README.md) is built over an explicit
closed ladder in a ZF host. [`TypedLowering`](SetTheory/Supported/TypedLowering.lean)
gives comprehension for fixed ordinary typed formulas, including parameters
at sorts above the result. The represented-chain interfaces in
[`TowerChainSupports`](SetTheory/Supported/TowerChainSupports.lean) and
[`TowerMixedSupports`](SetTheory/Supported/TowerMixedSupports.lean) handle
internally finite lengths and families. `chain_actions_agree` proves locality
to a support. [`TowerFrameSelection`](SetTheory/Supported/TowerFrameSelection.lean)
turns the proved least common frame into a uniformly definable operation
`mixedFrame`, with `mixedFrame_spec` for internally finite valid families.
[`marked_support_rigidity`](SetTheory/Supported/MarkedRigidity.lean)
eliminates marked parts of supports under its displayed marker and group
action hypotheses. These results do not assert a finite-satisfaction bank.

[`DerivativeChainMarkers`](SetTheory/Supported/DerivativeChainMarkers.lean)
preserves markers under represented support lifting.
[`TowerChainSingletons`](SetTheory/Supported/TowerChainSingletons.lean)
constructs an actual closed finite marked support for a singleton acted on
through an internally finite derivative chain.

[`TypedOperations`](SetTheory/Supported/TypedOperations.lean) constructs
unordered pairs, intersections, and relative complements between two proper
tower levels, using actual typed comprehension. Singleton reuses the literal
`singletonObject`. [`TypedOperationGraphs`](SetTheory/Supported/TypedOperationGraphs.lean)
represents all four operations by function graphs, and
[`TypedOperationLaws`](SetTheory/Supported/TypedOperationLaws.lean) proves
their displayed algebraic identities.
[`TypedOperationActions`](SetTheory/Supported/TypedOperationActions.lean)
proves that these operations commute with the actual upper and lower
derivative actions, using membership transport and extensionality.
[`TypedOperationDefinability`](SetTheory/Supported/TypedOperationDefinability.lean)
also proves definability when the levels vary.

[`TypedRelationsComprehension`](SetTheory/Supported/TypedRelationsComprehension.lean)
constructs actual objects for fixed sorted formulas. Its specializations
provide Kuratowski pairs, relation converse and cylinders, singleton classes,
subset relations, singleton images, projections, and bounded counterexample
witnesses. The selectors vary uniformly with their proper level lists;
[`TypedRelationsLaws`](SetTheory/Supported/TypedRelationsLaws.lean) and
[`TypedRelationsWitnessOperations`](SetTheory/Supported/TypedRelationsWitnessOperations.lean)
state their concrete readback laws. This neutral interface contains no
theory-specific operation tags.

[`OrdinalSampleEnumeration`](SetTheory/Order/OrdinalSampleEnumeration.lean)
selects actual increasing enumerations and proves their uniqueness by
internal induction. [`OrdinalSampleConcat`](SetTheory/Order/OrdinalSampleConcat.lean)
identifies the enumeration of two separated internally finite samples with
their represented concatenation, including both blocks of unchanged entries.

[`PositionedEvaluationTransport`](SetTheory/Recursion/PositionedEvaluationTransport.lean)
keeps recursive evaluation independent of the supported-tower implementation.
Its `eval_relates` theorem takes explicit definable position and value
relations and compatibility laws for two algebras. Definable ordinal
induction proves the relation for the actual represented evaluations.
`eval_commutes` specializes this to a definable map.

[`LocalEvaluation`](SetTheory/Recursion/LocalEvaluation.lean) assembles a
represented evaluator from a total definable local selector table.
[`LocalEvaluationLocality`](SetTheory/Recursion/LocalEvaluationLocality.lean)
proves locality over internal natural-number windows. The finite-language
[SelectorEntries](SetTheory/Supported/SelectorEntries.lean) takes a typed
formula and a context layout; callers supply their slots, parameters,
candidate sort and destination table.
[`SupportedAlgebra`](Theory/NF/FiniteAxioms/Evaluation/SupportedAlgebra.lean)
uses these generic APIs to evaluate all its fixed symbols and proves that
every internal term code evaluates in the indicated tower type.

For the finite NF clause presentation,
[`NumericalLocality`](Theory/NF/FiniteAxioms/NumericalLocality.lean) proves that
quantifier-free evaluation depends only on its listed atoms, over an
arbitrary ordered-ring signature structure. In a ZF host,
[`Satisfied.restrict`](Theory/NF/FiniteAxioms/FiniteSatisfaction/Restriction.lean)
constructs the intersection of a truth witness with a smaller cutoff.
`exists_bounded_iff` normalizes witness search to the actual powerset of that
cutoff. The zero-cutoff case is witnessed explicitly. For actual local
evaluation, [`WindowSatisfaction`](Theory/NF/FiniteAxioms/Evaluation/WindowSatisfaction.lean)
proves all forty literal clauses from the displayed window, common truth,
finite-support, and flag-conditioned index-agreement hypotheses. Its core
and local Cantorian subtheorems cover thirty-seven clauses without the last
two geometric hypotheses. Independent consumers are
[`NFFiniteSatisfaction`](../.github/tests/Theory/NFFiniteSatisfaction.lean),
[`PositionedEvaluationTransport`](../.github/tests/SetTheory/PositionedEvaluationTransport.lean),
[`SupportedTypedTower`](../.github/tests/SetTheory/SupportedTypedTower.lean),
[`SupportedTypedOperations`](../.github/tests/SetTheory/SupportedTypedOperations.lean),
[`SupportedTypedRelations`](../.github/tests/SetTheory/SupportedTypedRelations.lean),
[`NFSupportedLocalClauses`](../.github/tests/Theory/NFSupportedLocalClauses.lean),
and [`NFSupportedWindowSatisfaction`](../.github/tests/Theory/NFSupportedWindowSatisfaction.lean).

[`PreparedSatisfaction`](Theory/NF/FiniteAxioms/Evaluation/PreparedSatisfaction.lean)
discharges those geometric premises from the actual two-stage preparation.
The first coloring yields one bounded truth set and false marker bits;
actual restricted relation graphs yield finite common supports by internal
descent. The auxiliary hosted prefix sequence and propagated canonical
domains prove admission of the named indices, and the second coloring
identifies the adjacent names. The supplied global order selects represented
objects; the proof does not assume that this selection is equivariant.
These construction modules import neither NFU syntax nor machine code.
[Prepared support](Theory/NF/FiniteAxioms/Evaluation/PreparedRigidity.lean) ·
[Prepared index agreement](Theory/NF/FiniteAxioms/Evaluation/PreparedNamedAlignment.lean)

[`NFU.FiniteEvaluationSatisfaction`](Theory/NFU/FiniteEvaluationSatisfaction.lean)
instantiates the construction in the actual constructible host of the NFU
fixed-point model and transports bounded satisfaction back to that model.
[`NFU.Foundation.FiniteBank.proves_bank`](Theory/NFU/Foundation/FiniteBank.lean)
then supplies an ordinary derivation of the displayed finite-bank sentence
in NFU + adjunction Infinity + full CS. The entire internal omega is covered;
the theorem takes no finite-bank or satisfaction premise. Its public
[source consumer](../.github/tests/Theory/NFUSourceFiniteBank.lean) checks the
derivation directly and audits exactly `propext`, `Classical.choice`, and
`Quot.sound`. Pure NF, the independent Cantorian predicates, and their
optional composition retain their separate entry points.

## Before writing a lemma

| The result you need | Existing declaration |
| --- | --- |
| Renumbering states preserves a run | [`advance_rename` for a binary table](Machine/Binary/Renaming.lean) or [`advance_rename` for a register program](RegisterMachine/Renaming.lean) |
| Packing preserves the exact stopping time | [`haltsAfter_ofBinaryTable_iff`](Machine/Correspondence.lean) |
| Two certified tape fragments compose | [`Fragment.seq`](Machine/Fragment.lean) |
| Every index in a finite range passes a check | [`checkRange_sound` and `Interval.join`](Verification/Interval.lean) |
| A small reachable graph is closed under its decoded successors | [`Worklist.inspect` and `inspectMany`](Verification/Worklist.lean) return `Exploration next roots`. Its `.result` distinguishes closure, exhaustion, and a missing decoder row. Continue with `resume fuel exploration`, which retains the decoder and roots. To change the decoder, `Exploration.redecode` requires agreement on every visited row. `Exploration.closed` certifies the actual visited list and covers the roots after any resumptions; `check_sound` is the Boolean-check convenience theorem. |
| A sentence observes an endpoint reached during execution | [`eval_binaryObservationSentence_iff_execute`](SetTheory/BinaryObservation.lean) |
| An internal refutation forces an event known to be absent | [`models_consistency_of_refutation_implies`](Logic/Refutation.lean) |

See the [third-party notices](NOTICE.md) for the adapted proof and encoding modules.

## Choosing a proof backend

- **Named proofs.** Start with [formulas](ClassicalProof/Named/Formula.lean) for substitution, [syntax](ClassicalProof/Named/Syntax.lean) for deduction or [tautologies](ClassicalProof/Named/Tautology.lean) for propositional proofs. Add [numeric codes](ClassicalProof/Named/Codes.lean) only at a coding boundary. The [Hilbert derivation](ClassicalProof/Named/HilbertDerivation.lean) and [quantifier](ClassicalProof/Named/HilbertQuantifiers.lean) proofs have separate imports.
- **Arithmetic assumptions.** For named formulas, [definability](ClassicalProof/Arithmetic/Definability.lean) and [tree algebra](ClassicalProof/Arithmetic/TreeAlgebra.lean) require only `PAStructure`. Supply arithmetic laws and a chosen induction family for stronger results. [Transport](ClassicalProof/Arithmetic/Transport.lean) connects the two readings. For Mathlib syntax, [basic laws](Arithmetic/Model/BasicLaws.lean), [induction](Arithmetic/Model/Induction.lean) and [theory assembly](Arithmetic/Model/Theory.lean) let you specify exactly which sentences are admitted.
- **Membership theories.** [`Theory.provable_valid`](Logic/Membership/TheorySemantics.lean) applies to any axiom predicate. [I₃](Theory/I3/Model.lean) and [Berkeley](Theory/Berkeley/AxiomSemantics.lean) interpret their extra sentence over an arbitrary base. Import named presets separately.
- **Schemas and choice.** `Schemas.restrict` restricts Separation and Replacement independently. `ModelWithSchemas.mapBase` changes the base. [Square contexts](SetTheory/Square/Context.lean) expose Choice separately. For pointed DC use its [Foundation sentence](SetTheory/Choice/PointedSentence.lean) or [membership translation](SetTheory/Choice/Membership.lean). The AC-to-selection proof is [separate](SetTheory/Choice/FromChoice.lean).
- **Guarded arithmetic.** Supply [OmegaContext](Arithmetic/OmegaContext.lean) directly or use [OmegaZF](Arithmetic/OmegaZF.lean) for ZF and [OmegaZFC](Arithmetic/OmegaZFC.lean) for the extra Choice adapter. Choose the schema language independently. Only the [square adapter](Arithmetic/OmegaSquare.lean) imports square recovery.
- **Custom hierarchies.** Start with [union hierarchy syntax](SetTheory/Recursion/UnionHierarchySyntax.lean), supply a successor operation and its `DefinedFunction` reading for a [single step under Z](SetTheory/Recursion/UnionHierarchy/Step.lean), or use [ordinal recursion under ZF](SetTheory/Recursion/UnionHierarchy.lean). `Construction.result_history` gives the history below a chosen ordinal.
- **Internal embedding witnesses.** `internallyElementaryOn` concerns coded satisfaction. Use a calibration theorem to obtain preservation for external formulas. `MutuallyEmbeddable` supplies two internal injections. See the [assumption guide](Assumptions.md) before strengthening either conclusion.
- **Equational calibration.** The [internal translation](Theory/ZF/ORear/Internal/ZFToCGB2.lean) assembles [predicate soundness](Theory/ZF/ORear/Internal/PredicateSoundness.lean), [collection and separation](Theory/ZF/ORear/Internal/CollectionSeparation.lean) and [replacement](Theory/ZF/ORear/Internal/InternalReplacement.lean). Import just the needed stage when extending this calculus.
