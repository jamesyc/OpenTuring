# NF130 · pure New Foundations

This is a Lean 4.36.0 OpenTuring client for [R. Gutin's two-symbol machine](https://github.com/wlad-svennik/notes/tree/b09ba648e2c780902baed22d7158aa87188dd950/nf-bb130).
The target is **pure NF**, not NF plus Cantorian Sets or AxCount.
Its 130 working states are numbered 0–129. The [table](data/nf130.tm)
starts in state 0 on a blank two-way tape; the only halt action reads 0
in state 44, writes 0, moves left and enters terminal label 130.

**Full result, with the external interpretation:** the literal blank-tape
machine halts iff pure NF derives a contradiction. This is an external
equivalence. It neither proves that NF is consistent nor decides whether
this machine halts.

```lean
NF130.halting_iff_refutable :
  NF130.machine.Halts ↔ OpenTuring.Theory.NF.Axiom.Derives .bot
NF130.nonhalting_iff_consistent :
  ¬ NF130.machine.Halts ↔ OpenTuring.Theory.NF.Consistent
```

These declarations are in [EndToEnd](adapter/NF130Bridge/EndToEnd.lean.in),
**not** the default Lake target. The core is self-contained relative to
OpenTuring. For the reverse implication you also need the original, pinned
Gutin ZIP. See [verification](docs/verification.md).

## Run the checks

Use the matching library in this tree. From the repository root, run
the full check with the [pinned external archive](docs/interpretation.md):

```sh
python3 -B NF130/scripts/check-full.py /path/to/Pure_NF_130.zip
```

This command runs the core, compiles the external interpretation, then
checks all three equivalences against their public statement types and
Lean axioms. It is separate from the repository's Comparator checks.
For standalone export, use `bash NF130/scripts/export.sh ../nf130-export`
and run the same command from the new export root.

For faster checks **without** the reverse implication:

```sh
bash NF130/scripts/check-partial.sh          # Python source and replay checks
bash NF130/scripts/check-partial.sh --lean   # also build and test the Lean core
```

See [core reproduction](docs/reproduction.md) and [external interpretation](docs/interpretation.md)
for dependencies, archive hash and exact scope.
The [input record](docs/provenance.json) and [original dependency index](docs/original-closure.json)
describe the upstream Lean 4.35.0 proof, not declarations available in this
package. The original proof archive is not bundled.

## Proof map

Write **H** for halting of the literal machine and **G** for
`NF130.Calculus.Generated 2`, the alarm of the six-rule numerical calculus.

- **Physical execution.** [Table](formalization/NF130/Table.lean),
  [graph](formalization/NF130/Graph.lean) and [partial execution](formalization/NF130/Machine.lean)
  identify the literal machine. [Boot](formalization/NF130/Boot.lean) reaches
  a checkpoint after 432,108 steps. It does not prove nonhalting or even
  initialize all eight registers. [Physical startup](formalization/NF130/PhysicalStartup.lean)
  is the join with the controller, arithmetic, and missing register installation.
- **Register execution.** [Epoch simulation](formalization/NF130/RegisterEpoch.lean)
  relates register termination to G. [Scheduler](formalization/NF130/Scheduler.lean)
  handles eventual detection, not just a fixed number of program steps.
  [Calculus](formalization/NF130/Calculus.lean) defines the numerical rules;
  the [row test](formalization/tests/RowsConsumer.lean) compares their exact
  postfix encodings and order against the controller input.
- **G → pure NF refutes.** [NFModel](formalization/NF130/Interpretation/NFModel.lean)
  obtains an applicative interpretation from a pure NF model. A derivation
  of the alarm contradicts that interpretation, so NF consistency rules it out.
- **¬G → a model of NFU with adjunction infinity.** [Splitting](formalization/NF130/Interpretation/SplitModel.lean)
  recovers the rank-zero case and constructs an extensional applicative
  quotient. [NFUModel](formalization/NF130/Interpretation/NFUModel.lean)
  interprets membership with a sethood predicate. [NFURefutation](formalization/NF130/Interpretation/NFURefutation.lean)
  thus takes a refutation of **that** theory to G.

## Joining the two directions

[Calibration](formalization/NF130/Calibration.lean) proves H ↔ G.
[Nonhalting](formalization/NF130/Nonhalting.lean) composes the forward
direction with pure NF soundness. The converse requires a way to derive G
from a **pure NF** refutation. Guarded extensionality in the NFU model
does not supply unguarded extensionality for NF. The NFU result alone
does not finish that argument. No consistency assumption is established
here, and the target is external calibration, not an internal arithmetic
transfer or independence theorem.

[NFUBridge](formalization/NF130/NFUBridge.lean) supplies halting from an
NFU-with-infinity refutation. [Conditional](formalization/NF130/Conditional.lean)
requires the pure NF → NFU-with-infinity refutation transfer as an explicit
**premise**. The [endpoint client](formalization/tests/EndpointConsumer.lean)
checks that distinction and audits the named endpoints.

The [external interpretation](docs/interpretation.md) instead constructs
a pure NF model from the intermediate structure by changing domains. This
proves ¬G → NF consistency, giving the reverse implication directly without
that transfer premise. The end-to-end proof uses the same OpenTuring machine
and theory as the core, not an independently encoded copy.
