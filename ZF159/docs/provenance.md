# Provenance

The [original December 11 proof](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/December-11-bounds.md#zf159),
the [machine draft](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/zf159-20261210/DRAFT.md)
and its [import guide](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/zf159-20261210/IMPORTS.md)
are pinned to commit `0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b` in
Elliot Glazer's Busy Beaver repository. The archive credits GPT-6.3-Astra
with the AI-led ZF159 construction, mathematical analysis and draft. Its
[acknowledgements](https://github.com/elliotglazer/busy-beaver/blob/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/zf159-20261210/README.md#contributions-and-review)
credit the earlier proof machine, register design, Cryptids work, table and
proof changes, and negative-matrix work. The archive's MIT notice is in
[data/LICENSE.txt](../data/LICENSE.txt).

| Local file | Upstream file | SHA-256 |
| --- | --- | --- |
| `zf159.tm` | `machine.tm` | `bfec5b87c5c032dc3719e5a656cbe073f411dd2d79c97b58a7c9ab1300a71a16` |
| `instructions.json` | `instructions.json` | `cd3f3ece5a09204c582858be8d925f37da6eb9f0a0af58b2d357e84f20c5364d` |
| `word.txt` | `word.txt` | `3c047b3f6ac74b1ded7254247102256d3121a318dac59a5a1808b00b580c0773` |

The literal uses states 0 through 158 and separate terminal 159. The
only terminal transition reads zero in state 101, writes zero and moves
right. It counts as one physical move. The membership sentence detects
the missing row immediately before this move.

The Lean decoder includes the five additional windows reached by
taking all positive returns, including the three off-list returns in
the draft. Compact instruction labels omit the two deleted sites of
each of the 70 shortened pushes. This yields the push block already
used by OpenTuring's shared emitter proof. The complete simulation
checks both branches of every conditional subtraction.
