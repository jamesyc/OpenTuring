# Original verification record

These figures describe the initial NF130 client on
[OpenTuring b8fbae6e](https://github.com/jamesyc/OpenTuring/tree/b8fbae6e11202cf0ae822c5a6a05d31a0363246c),
not a fresh check of a modified checkout. Use [the full check](interpretation.md)
to verify the current sources.

## Core

The [reproduction checks](reproduction.md) were exercised in two stages.
Python matched the 260 literal rows, 131 graph vertices including the terminal,
432,108-step prefix and complete tape support, controller (1,645 instructions,
2,420 phases, 2,444 segments), and generated macro proofs. A one-character
change to the first postfix row in a temporary fixture failed the Lean row test.

Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`,
checked 56 NF130 implementation modules and their public root against 190
OpenTuring modules. The direct check used pinned dependencies and an isolated
Lean search path. It reused 25 machine objects from the verified native build
after matching sources, and compiled the other 32 machine modules, including
the root. It checked all five client files independently. The common library
cache was selected by transitive source fingerprints; the local vendor files
and the nine Git revisions were compared with the pinned dependency set.
This was not a clean Lake build, a comparator run, or a replay of Gutin's
entire formalization.

The [endpoint client](../formalization/tests/EndpointConsumer.lean) checks
statement types and rejects unexpected Lean axioms. Direct axiom reports:

```text
'NF130.halts_iff_generated_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'NF130.refutation_of_halting' depends on axioms: [propext, Classical.choice, Quot.sound]
'NF130.nonhalting_of_consistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'NF130.nfu_infinity_model_of_nonhalting' depends on axioms: [propext, Classical.choice, Quot.sound]
'NF130.halting_of_nfu_infinity_refutation' depends on axioms: [propext, Classical.choice, Quot.sound]
'NF130.halts_iff_nf_refutation_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'NF130.terminal_iff' depends on axioms: [propext, Quot.sound]
'NF130.all_accessible' depends on axioms: [propext, Quot.sound]
```

These reports concern Lean's foundational axioms. They do not remove a
theorem's hypotheses. In particular the transfer premise in
`halts_iff_nf_refutation_of_transfer` is not proved by the core.

## Separate external verification

The [interpretation check](interpretation.md) uses 12 selected upstream
sources. Their Lean 4.36.0 port compiled in 43 units. The checked units
matched a fresh regeneration from the two SHA-256-pinned archives. The four
local adapter files were rechecked against those objects and the same core
in an isolated directory. The two legacy inputs were copied byte-for-byte.
The endpoint check tested the literal machine against OpenTuring's own
`NF.Provable .bot` and `NF.Consistent` types. Each declaration below depends
on exactly `propext`, `Classical.choice`, and `Quot.sound`:

- `NF130Bridge.generated_iff_refutable`
- `NF130.halting_iff_refutable`
- `NF130.nonhalting_iff_consistent`

The check used staged compilation, not one uninterrupted fresh Lake build.
The optional interpretation itself has no transfer or consistency premise.
