# Sources and provenance

The OpenTuring components adapt the earlier
[I0-451](https://github.com/jamesyc/BusyBeaver/tree/c21d16f31f0846eff977cdcff9fb95833a796275/I0-451)
and [I0-469](https://github.com/jamesyc/BusyBeaver/tree/c21d16f31f0846eff977cdcff9fb95833a796275/I0-469)
work on arithmetic, constructibility, rank embeddings, and forcing.
The first-limit construction adapts James Chang’s MIT-licensed
[archived proof](https://github.com/jamesyc/BusyBeaver/tree/61baf09abe83a0d1cc2382c80db65f0a12413ffa/I0-469/ProofSources/I0469)
to the public rank-and-choice theory in OpenTuring. The
[manifest](../formalization/lake-manifest.json) records the build dependencies.
The [vendor notes](../../Vendor/README.md) document Foundation and its license.

In a Foundation model of ZF, the encoded I₀ sentence is equivalent to the
full proper-ultrapower witness specified in the formalization. The witness
includes the local collapse data, elementary restrictions on constructible
stages, and a graph in the relative constructible class for the restriction
to the lower rank. The resulting class map is elementary for ordinary
first-order formulas. [Sentence calibration](../../OpenTuring/Theory/I0/ProperUltrapower.lean) ·
[Class map](../../OpenTuring/Theory/I0/ClassMap.lean)

ChatGPT assisted with the Lean development and verification. See the
[verification record](reproduction.md) for the current port and the
[repository license](../../LICENSE) for the local work.
