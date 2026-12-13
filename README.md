# OpenTuring - for Turing Machine Formalization

OpenTuring is a reusable Lean 4 library for proofs about Turing machines, for quickly formalizing such proofs in Lean. Starting with a binary transition table, you can check a run from a blank tape or write down the claim “this machine halts on a blank tape” as a sentence of first-order set theory. If you designed the machine to run a register program, you can import the library and use the library’s simulation lemmas to prove that it runs the program correctly.

**[OpenTuring library README](OpenTuring/README.md)** — find the modules to reuse for your proof and follow a worked two-state example.

Build the library from the repository root with `lake build OpenTuring`.

## Reproduction and Machine Proofs

This repo contain individual machines as projects for blank-tape halting and independence of explicit binary Turing machines.  

Run `bash check.sh` from the repository root to check all machines. To check one, run `bash check.sh MACHINE`, replacing `MACHINE` with its folder name. Add `--full` to build and audit its proof. Each machine’s README gives its toolchain and standalone reproduction instructions.

For a portable bundle, machines with an exporter support `bash MACHINE/scripts/export.sh NEW_DIRECTORY`. For [Palomar preflight](.github/workflows/palomar-preflight.yml), supply the machine
folder name and the full commit SHA.

The repository uses the [MIT license](LICENSE). [Vendored libraries](Vendor/README.md) retain their own notices.
