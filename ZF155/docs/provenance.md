# Table and conventions

The canonical input is [`data/zf155.tm`](../data/zf155.tm). Rows
are numbered from zero. Each row gives the transitions on zero and one,
in that order. The machine starts in state 0 on a blank two-way tape.
The only undefined action is state 101 on zero. The terminal representation
writes one and moves right on this transition. Projection to the partial
table forgets this final write and move.

After 42,692 steps the head is at position −8 in state 88. Reading 36
complemented bits leftward, least significant bit first, gives address 1.
The [generator](../scripts/generate.py) starts there and follows both
branches of each decrement. The [decoder](../formalization/ZF155/Machine/Decoder.lean)
checks all 2,313 sites against the table.

The proofs use the repository's OpenTuring library, including its unary decoder,
Cantor pairing, formula semantics, and witness-hull construction.

Section 4 of the [publicly released ZF159 construction][upstream] presents
the guarded hull as a single axiom, `G`. ZF155 emits congruence, guarded
vacuity and the negative hull separately. The [rule adapter](../formalization/ZF155/Search/Rules.lean)
uses OpenTuring’s restricted implication rules to recover `G` for the
[proof transfer](../../OpenTuring/Calculus/GuardedHull/Refutation.lean).

[upstream]: https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/zf159-20261210/DRAFT.md#4-the-exact-numerical-calculus
