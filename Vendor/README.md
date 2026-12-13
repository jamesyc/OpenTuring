# Vendored Lean libraries

`Foundation/` contains the Lean 4.36 port used by OpenTuring. The
upstream base is FormalizedFormalLogic/Foundation at
`b2d8f55e995dede4fdb809423bb4e83f55c14446`. The migrated files carry
the local proof-performance and mathlib compatibility changes. The previous
ZF171 directory records the exact source bytes used to consolidate this copy.
[Upstream revision](https://github.com/FormalizedFormalLogic/Foundation/tree/b2d8f55e995dede4fdb809423bb4e83f55c14446)
· [Pre-migration ZF171 source](https://github.com/jamesyc/BusyBeaver/tree/8510b42fd1a7d78468ad7649a0e23424492e4719/ZF171/Vendor/Foundation)
· [Apache-2.0 license](FOUNDATION_LICENSE)

The two Foundation JSON records came from the I3-276 package. They identify
upstream sources and their tree at the recorded revision. Use the checked-in
Lean files to reproduce the patched build.
[Provenance](FOUNDATION_UPSTREAM_PROVENANCE.json) · [Upstream tree](FOUNDATION_UPSTREAM_TREE.json)
