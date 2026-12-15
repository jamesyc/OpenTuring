# Third-party notices

Parts of the named calculus, CGB2 interpreter, O’Rear proof translations,
PA completeness and internal arithmetic, and machine simulations adapt Google
DeepMind’s Cryptids sources, copyright 2026 Google LLC. Changes include native
Turing programs and traces, shared pairing and substitution operations, and
separate standard and model-internal proofs. Apache-licensed adaptations
retain their file notices and use the license below.
[Upstream source revision](https://github.com/google-deepmind/cryptids/tree/272ee417001e81d245a497d6b3ceb1e8ecd0a380/Cryptids) · [Apache 2.0 license](LICENSE-APACHE)

The register tree and parts of the unary decoder derive from James Chang’s
[register-machine development](https://github.com/jamesyc/BusyBeaver/tree/bd3f7575b2277addb6c043201b0404d6016564be/ZF192)
and Google’s [adaptations](https://github.com/google-deepmind/cryptids/blob/272ee417001e81d245a497d6b3ceb1e8ecd0a380/third_party/jamesyc_busybeaver/README.md).
Files marked MIT retain their original notices.

[Applicative splitting](Calculus/Applicative/Splitting.lean) and its
[quotient](Calculus/Applicative/SplittingQuotient.lean) adapt, respectively,
`Rising.lean` and `RisingQuot.lean` from the authorized
[NF132 predecessor](https://github.com/elliotglazer/busy-beaver/tree/0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b/research-notes/nf132-20261210/predecessor/lean)
at revision `0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b`. The seven-row
NFCS149 instance was constructed separately, without consulting another
NFCS149 formalization.

The repository’s [MIT license](../LICENSE) applies to the original OpenTuring code.
