# Turing Machine Formalization

`Turing` is a Lean 4 library for proofs about Turing machines. Starting with a
binary transition table, you can check a run from a blank tape or write down the
claim “this machine halts on a blank tape” as a sentence of first-order set
theory. If you designed the machine to run a register program, you can use the
library’s simulation lemmas to prove that it runs the program correctly.

**[Turing library README](Turing/README.md)** — find the modules to reuse for
your proof and follow a worked two-state example.

Build the library from the repository root with `lake build Turing`.

## Machine proofs

These projects study blank-tape halting and independence for explicit binary
Turing machines. Each links to its transition table and theorem statement.

| Project | Working states | Theory |
| --- | ---: | --- |
| [PA196](PA196/README.md) | 196 | Peano arithmetic |
| [ZF155](ZF155/README.md) | 155 | First-order ZF |
| [ZF171](ZF171/README.md) | 171 | First-order ZF |
| [ZF180](ZF180/README.md) | 180 | First-order ZF |
| [ZF186](ZF186/README.md) | 186 | First-order ZF |
| [ZF192](ZF192/README.md) | 192 | First-order ZF |
| [ZF207](ZF207/README.md) | 207 | First-order ZF |
| [ZF209](ZF209/README.md) | 209 | First-order ZF |
| [I3-276](I3-276/README.md) | 276 | ZFC + I₃ |
| [I3-334](I3-334/README.md) | 334 | ZFC + I₃ |
| [I3-380](I3-380/README.md) | 380 | ZFC + I₃ |
| [I0-387](I0-387/README.md) | 387 | ZFC + I₀ |
| [I0-451](I0-451/README.md) | 451 | ZFC + I₀, with additional assumptions involving a Berkeley cardinal |
| [I0-469](I0-469/README.md) | 469 | ZFC + I₀ |
| [B279](B279/README.md) | 279 | ZF + a Berkeley cardinal |

The ZF and large-cardinal results are conditional. The project statements
spell out the consistency, soundness, and proof assumptions used in each
result.

## Reproduction and Palomar

Run `bash check.sh` from the repository root to check all machines. To check one,
run `bash check.sh MACHINE`, replacing `MACHINE` with its folder name. Add
`--full` to build and audit its proof. Each machine’s README gives its toolchain
and standalone reproduction instructions.

For a portable bundle, machines with an exporter support
`bash MACHINE/scripts/export.sh NEW_DIRECTORY`. For
[Palomar preflight](.github/workflows/palomar-preflight.yml), supply the machine
folder name and the full commit SHA.

The repository uses the [MIT license](LICENSE). [Vendored libraries](Vendor/README.md)
retain their own notices.
