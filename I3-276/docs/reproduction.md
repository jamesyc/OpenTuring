# Reproducing I3-276

Run from `I3-276/` with Python 3 and elan on `PATH`.

```sh
bash scripts/check.sh
```

The script verifies the exact machine bytes, paper appendix, and standalone Challenge,
reconstructs the [decoded register graph](../data/source.json), and checks the
packed Lean decoder directory against the recovered graph.

Run `python3 scripts/check.py` for the same source checks directly. The Python checker also
contains the generators and the independent register graph recovery.

```sh
python3 scripts/check.py --write literal
python3 scripts/check.py --write challenge
python3 scripts/check.py --write decoder
python3 scripts/check.py --write all
python3 scripts/check.py --recover-graph
```

`--write all` regenerates the literal table before the Challenge. The decoder
still checks the recovered graph against `data/source.json` before writing.

The full check uses the pinned Lean 4.36.0 toolchain and Mathlib revision.

```sh
(cd formalization && lake exe cache get)
bash scripts/check.sh --full
```

The Mathlib cache is optional. Full mode builds the Challenge, Solution, and
halt gate and runs [Audit.lean](../formalization/Audit.lean). The audit checks imported I3-276
proof declarations and reports the axiom dependencies of both compared
declarations, the literal tape replay, the simulations, and the calibration. It
permits `propext`, `Classical.choice`, and `Quot.sound`. The two placeholders in
the standalone Challenge are isolated from the Solution's imports.

Lake runs two concurrent build jobs by default in the check script. Set
`LEAN_NUM_THREADS=1` for a serial build or raise it if memory permits. Each Lean
process uses one worker and has a 2,048 MiB memory cap.

To build outside the checkout, export the machine with its OpenTuring and Foundation
sources and the root Lake files. From `I3-276/`, choose a new directory.

```sh
bash scripts/export.sh /path/to/new-bundle
cd /path/to/new-bundle/I3-276
bash scripts/check.sh --full
```

Run the statement comparison and independent kernel replay on Linux with
Bubblewrap and user namespaces enabled. Place the checkout or bundle under a
sandbox-readable path such as `/opt`. From the machine directory, run

```sh
(cd formalization && lake comparator --config comparator.json)
```

Palomar uses project path `I3-276/formalization`, configuration
`I3-276/formalization/comparator.json`, and
[formalization metadata](../formalization/formalization.yaml) at the submitted commit.

## Verification record

On the previous revision,
Lean 4.36.0 checked `Challenge`, `Solution`, and `HaltGate`. Its audit covered
1,349 declarations in 92 proof modules. The permitted Lean axioms for
`I3_276.exactClaim` and `I3_276.nonhalting_iff_consistency` were `propext`,
`Classical.choice`, and `Quot.sound`. The startup check covered all 106,890
steps and eleven zero scheduler registers.
Comparator stopped during Bubblewrap setup before checking either statement.

## Paper

Build the paper from `I3-276/` with Tectonic.

```sh
tectonic --outdir paper paper/i3-276.tex
```
