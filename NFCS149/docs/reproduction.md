# Reproduction

## Standard environment

Install the official Lean toolchain specified in `formalization/lean-toolchain`:
`leanprover/lean4:v4.36.0`. Use the checked-in manifests rather than running
`lake update`. Mathlib is pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

With `lean` and `lake` on `PATH`, from the repository root:

```sh
(cd NFCS149/formalization && lake exe cache get)
bash check.sh NFCS149
bash check.sh NFCS149 --full
```

The default machine build compiles `NFCS149`, `Challenge`, and `Solution`.
`NFCS149` imports `Independence`, which supplies the proved shared finite-bank
derivation to the reusable `IndependenceReduction` theorems. The final public
statements retain their explicit consistency or arithmetic soundness assumptions.
`--full` builds the registered `Audit` target (including all of its imported
audit modules), checks each `tests/*Consumer.lean` file in a separate Lean
process, then runs `Audit.lean`, rejects every dependency outside
`propext`, `Classical.choice`, and `Quot.sound`, and compares its printed inventory
with `docs/axioms.txt`. Source checks reject `sorry`, `admit`, custom `axiom`
declarations, and `native_decide` in the new machine proof files.

The first build also compiles needed OpenTuring and dependency modules. The
machine compilation uses a 2048 MiB Lean allocation cap; the printed aggregate
audit is run with a 3072 MiB allocation cap. These are allocation limits, not
measured resident-memory bounds. Recorded measurements
and their limits are in [verification.md](verification.md).

## Independent data checks

```sh
cd NFCS149
python3 scripts/machine_data.py
python3 scripts/replay.py
python3 scripts/controller_certificate.py
python3 scripts/macro_certificate.py
```

`machine_data.py` checks the designated SHA-256 values, every transition,
terminal action, row-word order, and generated native/packed Lean sources.
The graph reachability report ignores tape feasibility; it is not a claim that
the blank run visits every state.

`replay.py` executes the raw table with a set of marked integer tape positions.
It checks the exact state, absolute head position, support, and packed halves
after 431,118 transitions against `data/boot.json`. It also changes the initial
written bit as a negative control and checks that the resulting endpoint differs.
This Python check is independent evidence. The Lean startup theorem is proved
separately by kernel reduction of finite packed steps.

The deterministic commands for regenerating the finite literals are:

```sh
python3 scripts/machine_data.py --write
python3 scripts/replay.py --write
python3 scripts/controller_certificate.py --write
python3 scripts/macro_certificate.py --write
```

## Trust boundary

`replay_segment 128 balanced` uses native evaluation only to propose endpoints.
Each segment is justified by a kernel-checked equality proof, and the segments
are joined using `PartialRun.advance_join`. The accepted theorem does not use
`native_decide`, a trusted replay oracle, or a custom axiom.

`native_boot` identifies the packed projection of the native configuration.
This projection forgets the absolute head coordinate and trailing blank tape
cells. Therefore the Lean theorem certifies the relative tape endpoint; the
reported absolute coordinate -10 is an independently replayed Python result.
`BootFrame` recovers a translated seven-block native frame from that checked
endpoint. `PhysicalStartup` then proves the actual missing-register
installation and cold-stack cleanup, reaching the first ordinary search
epoch. This later theorem does not assume the eighth block was present at
the 431,118-step checkpoint.

## Export

To export this machine together with the shared source packages:

```sh
bash NFCS149/scripts/export.sh /absolute/path/to/new-directory
```

The release inventories cover the **standalone export**, not the entire
monorepo. Run `python3 NFCS149/scripts/source_manifest.py` from either root.
For a new release, review the changes, use `--write` once, and check again.
The JSON index covers Lean files under `OpenTuring`, `Vendor`, `.github/tests`
and `NFCS149/formalization`. The SHA-256 list covers that index and all other
export files except the list itself. Updating hashes is not a proof replay.

In the standalone export, run `bash NFCS149/scripts/check.sh --full`; the
common exporter does not include the repository-wide `check.sh` dispatcher.

The requested repository ZIP contains all original repository source packages
plus the additions, without build caches. The exporter instead creates the
smaller standalone source bundle for this one machine. Both use ordinary Lean
installations and fetch pinned external dependencies.

The [comparison manifest](../formalization/comparator.json) selects eleven
statements. See the [verification report](verification.md) for the local
Comparator replay. The project has not been submitted to Palomar.

The new independent interfaces can be checked from the repository root with:

```sh
python3 .github/ci/check_consumers.py --case nf-finite-satisfaction \
  --case positioned-evaluation-transport --case supported-typed-tower \
  --case supported-typed-operations --case supported-typed-relations \
  --case nf-supported-local-clauses --case nf-supported-window-satisfaction \
  --case nf-prepared-rigidity --case nf-prepared-geometry --case nfu-source-finite-bank
```

The final machine contract and its transitive axiom audit can
also be checked directly after building the machine:

```sh
cd NFCS149/formalization
lake build +NFCS149.IndependenceAudit
lake env lean tests/IndependenceConsumer.lean
```

See the [verification report](verification.md) for the scope of the historical
receipts. Do not use them to certify a different source inventory.
