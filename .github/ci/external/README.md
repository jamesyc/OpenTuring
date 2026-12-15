# An external source-export compatibility check

From a checkout or a library-only [source export](../../../OpenTuring/README.md), run:

```sh
python3 .github/ci/check_suite.py run external:future-consumer
```

Use the pinned Lean toolchain. If you already have the pinned Git dependencies,
add `--dependency-cache /absolute/path/to/.lake/packages` to reuse them.
The checker exports the library again into a temporary directory, checks that
every exported fixture matches the checkout, and builds those shipped sources
in a sibling Lake package with a path dependency. It does not reuse OpenTuring or
vendored Foundation build artifacts, the original checkout, or the caller's
`LEAN_PATH` or `LEAN_SRC_PATH`. By default Lake fetches missing dependencies
at their pinned revisions. A cached run trusts the supplied provider artifacts and can write new provider
build artifacts there; omit the cache option for a pristine-provider check.
The final report checks the actual OpenTuring
module artifacts against the fixture import closure.

* [Literal](Literal.lean) defines all four rows of a new two-state terminal
  machine. The kernel checks its blank-tape replay, including the final write
  and move, that it stops at tick 3, and that it has not stopped by tick 2.
* [ArithExtension](ArithExtension.lean) adjoins a caller's arbitrary closed
  arithmetic sentence to PA. The same native certificate proves that every
  model of that extension satisfies the coded bound at 3 but not at 2.
* [WeakArithmetic](WeakArithmetic.lean) defines a guarded program on three
  registers and certifies both branches for arbitrary models of IΣ₁: a zero
  source leaves the store unchanged, and a nonzero source is decremented
  before the destination is incremented. The fixture rejects imports of
  OpenTuring's full PA model and named theory adapters. It does not assert
  that the PA binary-history interpretation works under IΣ₁.
* [NFExtension](NFExtension.lean) adjoins a caller's arbitrary closed
  membership sentence to pure NF and verifies its interpretation. It checks
  that the extension inherits NF's universal set without importing Cantorian
  Sets, NFU or ZF. It assumes a model, not consistency of the extension.
* [SetExtension](SetExtension.lean) adjoins a caller's arbitrary closed
  membership sentence to ZF. The checked reading builds the arithmetic inside
  a model of that theory and uses the same native certificate. It also proves
  that the separate arithmetic and membership sentences have equivalent
  semantics for any standard bound, with arithmetic interpreted on the
  model's internal `ω`.
* [BerkeleyChoice](BerkeleyChoice.lean) combines the existing Berkeley axiom
  with pointed dependent choice over ZF. It identifies the exact resulting
  model conditions and derives the required set-theory prerequisites from
  the extended axiom predicate rather than assuming pointed DC in the host.
* [ExpandedLanguage](ExpandedLanguage.lean) separately composes an axiom
  package in a named language with an extra binary relation. This does not
  enlarge or identify any set theory's existing separation or replacement
  schemas.

These are downstream files and need no edits to any machine registry,
transition decoder, or library theory list. All model claims are conditional
on the displayed model assumptions. The checks neither establish existence
of those models nor assert that a model's naturals are all standard.
