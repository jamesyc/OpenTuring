# Source provenance

The [279-state table](../data/berkeley-279.tm) has SHA-256
`f9e2d777fe666c461d6369bba1c3ef53b0ba14fcbe48980e24982f75314dc8f2`.
The [emitter graph](../data/emitter-graph.json) extends the
[pinned ZF171 register program](https://github.com/jamesyc/BusyBeaver/tree/8510b42fd1a7d78468ad7649a0e23424492e4719/ZF171).

The Berkeley axiom follows Bagaria, Koellner and Woodin. The graph construction
adapts Mohammd’s rigidity argument. [Large Cardinals Beyond Choice](https://doi.org/10.1017/bsl.2019.28) · [Strong Rigidity and Elementary Embeddings](https://arxiv.org/abs/2505.00633)

The source outliner derives from [Andrew Wade’s generator](https://github.com/jeff87654/busy-beaver/tree/cde3649e0f1f3ae57454be7a5bed8bf19f8115d7/ZF/generator).
The proof adapts the ZF171 register simulation and relation compiler, the I0-451
parameter-envelope and least-ordinal arguments, and Google’s Cryptids CGB2 decoder.
[ZF171 interpretation source](https://github.com/jamesyc/OpenTuring/tree/ef71a41a8fa406b5a0379bd6edfa68f98d7cc468/ZF171/formalization/ZF171/Interpretation) · [Dependency provenance](../../Vendor/README.md) · [MIT and MIT-0 notices](../licenses/) · [Apache notice and license](../../OpenTuring/NOTICE.md)

The shared packed header scanner and its trace proofs come from the
[I3-276 decoder at OpenTuring commit `ef71a41a`](https://github.com/jamesyc/OpenTuring/tree/ef71a41a8fa406b5a0379bd6edfa68f98d7cc468/I3-276/formalization/I3_276/Machine).
