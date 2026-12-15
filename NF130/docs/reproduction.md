# Reproducing the NF130 development checks

Use this folder as `NF130/` directly under the matching OpenTuring source tree.
The machine's Lake project requires the repository root at `../..`, including
`Vendor/`. Use Lean 4.36.0 and the checked-in Lake manifest; the first Lake
build needs access to its pinned dependencies. Run from the repository root:

```sh
# Python only: no compilation or external proof archive.
bash NF130/scripts/check-partial.sh

# Repeat those checks, build the machine package and check its clients.
bash NF130/scripts/check-partial.sh --lean
```

The root dispatcher and CI use `NF130/scripts/check.sh`. For this package,
`--full` enables the Lean **core** check above. It does not certify the
two-way bridge, which needs a separate pinned archive as described below.

1. [Table check](../scripts/machine_data.py): compare [nf130.tm](../data/nf130.tm)
   with the SHA-256 of R. Gutin's [published table](https://github.com/wlad-svennik/notes/blob/b09ba648e2c780902baed22d7158aa87188dd950/nf-bb130/Pure_NF_130.tm),
   `e940213094bc0a60429cc3e965d118ac7a3dfc78afa2c1d3894c4de59af09584`.
   Check the generated Lean tables, all 260 rows, the sole terminal action
   and graph accessibility. Graph accessibility is not blank-run reachability.
2. [Replay](../scripts/replay.py): compare the blank tape after 432,108
   transitions against the checkpoint and generated Lean source, with a
   changed-start negative control. This is a finite prefix only.
3. [Controller](../scripts/controller_certificate.py): check the six input words,
   2,420 controller phases and [generated macros](../scripts/macro_certificate.py). The [row client](../formalization/tests/RowsConsumer.lean)
   checks that the calculus reads exactly those words in that order.
4. [Native client](../formalization/tests/NativeConsumer.lean),
   [split client](../formalization/tests/SplitConsumer.lean) and
   [pure NF client](../formalization/tests/PureNFConsumer.lean): check theorem
   types, import boundaries and the Lean axioms of selected declarations.
   The clients distinguish execution of the literal machine from soundness of
   a numerical calculus. Neither check alone connects them.

These are instructions, not a record of a successful clean build. They do
not replay the original Lean 4.35.0 archive or run Comparator. A successful
development check is not a proof of the full halting equivalence or an
internal arithmetic transfer. For the two-way proof run [the full check](interpretation.md).
