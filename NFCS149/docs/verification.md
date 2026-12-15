# Verification scope

## Current source

The [proof inventory](validation/proof-sources.json) and
[standalone manifest](source-manifest.sha256) identify the files in this
revision's portable export. See [reproduction](reproduction.md) for commands.

Lean 4.36.0 built NFCS149, Challenge, Solution and Audit. The package
consumers passed and the axiom report matched [axioms.txt](axioms.txt).
Linux Comparator matched all eleven [configured declarations](../formalization/comparator.json).
Lean's default kernel accepted the Solution under a 4 GiB limit.

The final claims distinguish their assumptions: exact consistency and
refutation calibration are equivalences; negative unprovability assumes
NF+CS consistency; both unprovability directions and both consistent
extensions assume `SigmaOneSound withCS`. The proof does not assert
consistency or arithmetic soundness of NF+CS itself.

## Earlier verification results

The following toolchain, measurements and verification records are inherited
from [`e1df51c`](https://github.com/jamesyc/OpenTuring/tree/e1df51c4418700b01b90e3a96979c2eded057c02/NFCS149/docs).
The recorded direct checks include the final assembly and its independent
consumer. They do not extend to later refactors.
[Source theorem](../../OpenTuring/Theory/NFU/Foundation/FiniteBank.lean) ·
[Machine theorem](../formalization/NFCS149/Independence.lean) ·
[Audit](../formalization/NFCS149/IndependenceAudit.lean) ·
[Consumer](../formalization/tests/IndependenceConsumer.lean)

### Source and toolchain identities

| Item | Identity |
| --- | --- |
| Lean | Official `leanprover/lean4:v4.36.0` |
| Lean release commit | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Official Lean archive SHA-256 | `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` |
| Mathlib pin | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

The [machine provenance](provenance.md) identifies the public inputs.
See also the [dependency pins](validation/pinned-dependencies.json).

### Direct theorem checks (historical, not a fresh package build)

| Command in `NFCS149/formalization` | Exit | Elapsed | Largest child RSS |
| --- | --- | --- | --- |
| `lake env lean -j1 -M2048 NFCS149/Independence.lean` | 0 | 3.213 s | 1,506,772 KiB |
| `lake env lean -j1 -M2048 NFCS149/IndependenceAudit.lean` | 0 | 2.216 s | 1,574,836 KiB |
| `lake env lean -j1 -M2048 tests/IndependenceConsumer.lean` | 0 | 1.807 s | 1,574,836 KiB |
| `lake env lean -j1 -M2048 NFCS149.lean` | 0 | 2.619 s | 1,515,076 KiB |
| `lake env lean -j1 -M2048 Challenge.lean` | 0 | 2.012 s | 1,522,072 KiB |
| `lake env lean -j1 -M2048 Solution.lean` | 0 | 1.816 s | 1,522,896 KiB |
| `lake env lean -j1 -M2048 Audit.lean` | 0 | 2.218 s | 1,584,944 KiB |

All commands except the consumer also wrote their corresponding public
`.olean` artifacts. All completed without diagnostics other than the audit's
requested axiom printouts. The exact final audit requires equality with
`{propext, Classical.choice, Quot.sound}` for the source bank and all nine
final theorem roots. The actual aggregate audit output regenerated the
173-line `docs/axioms.txt` fixture after successful compilation.
Exact commands, exit statuses, timestamps, memory samples, and output hashes
are retained in [the direct-check receipts](validation/direct-checks.json).
The [contract check](validation/preserved-contracts.json) compares the six
original theorem statements in both Challenge and Solution with the
[earlier OpenTuring revision](https://github.com/jamesyc/OpenTuring/tree/e1df51c4418700b01b90e3a96979c2eded057c02/NFCS149/formalization).

## Trust and measurement conventions

The machine check script runs independent literal data, controller, macro
and 431,118-step replay checks. Its full mode builds `NFCS149 Challenge Solution
Audit`, compiles each machine consumer in a separate process, runs the
enforced transitive kernel-axiom checks, and compares the
printed inventory with `docs/axioms.txt`.
[Script](../scripts/check.sh) · [Replay](../scripts/replay.py)

Lean compilation uses an allocation cap of `-M2048`; the printed aggregate
audit command uses `-M3072`. Allocation limits are distinct from measured
resident memory. Largest child RSS is the maximum waited-child process
measurement. Sampled aggregate RSS sums concurrent descendants and can
double-count shared pages; its sampling can miss short-lived peaks.

Local comparison and external publication checks are reported separately;
no external publication, upstream push, or release is claimed.
