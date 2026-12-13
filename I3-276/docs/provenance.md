# Source provenance

The [transition table](../data/i3-276.tm) has SHA-256 digest `fcf17b455fb6519203d210b02cb38a99b662dcdf73b73e59be767e503133b663`. The checker reconstructs the [register graph](../data/source.json) from the literal table and verifies the generated Lean decoder.

The proof reuses the I3-334 calculus, proof compiler, set-theoretic interpretation, and scheduler contracts through [OpenTuring](../../OpenTuring/). The standalone I3-276 Challenge preserves the common theory definitions from the I3-334 Challenge. The [Palomar metadata](../formalization/formalization.yaml) records the source revisions. The arithmetic induction in `OpenTuring.Search.Arithmetic.SourceCantor` follows the Cantor-code lemmas in the PA196 arithmetic scheduler.

The [Foundation sources](../../Vendor/Foundation/) retain their [upstream provenance](../../Vendor/FOUNDATION_UPSTREAM_PROVENANCE.json), [tree record](../../Vendor/FOUNDATION_UPSTREAM_TREE.json), and [license](../../Vendor/FOUNDATION_LICENSE). The Lean 4.36 Mathlib compatibility changes come from the ZF171 port. The I3-276 package retains its original [MIT license](../../LICENSE).
