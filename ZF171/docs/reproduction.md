# Reproducing ZF171

From `ZF171`, run the source checks with Python 3.10 or later.

```sh
bash scripts/check.sh
```

The checker verifies the original bytes of `data/zf171.tm`, all 342 entries in the Lean table, the generated Challenge, and the decoder graph. It also checks the entire ZF171 tape at the entry to the enumerator.

## Lean build and axiom audit

Install [elan](https://github.com/leanprover/elan) and put its executables on `PATH`. The toolchain and manifest in `formalization/` pin Lean 4.36.0 and Mathlib.

```sh
(cd formalization && lake exe cache get)
bash scripts/check.sh --full
```

The Mathlib cache is optional. Lake uses the local [OpenTuring library](../../OpenTuring/README.md) and [Foundation sources](../../Vendor/README.md). The Challenge generator reads the published O’Rear definitions from [StatementORear.lean](../formalization/ZF171/StatementORear.lean).

The full check audits 29 declarations, including all four Comparator roots, against [the recorded axiom output](axioms.txt). It also compares the decoder graph extracted from Lean with the graph independently obtained from the exact table. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Verification record](verification.md)

## Standalone supplement

From `ZF171/`, export the machine, OpenTuring, vendored sources, and notices to a new directory. Run the same checks inside the bundle.

```sh
bash scripts/export.sh /path/to/zf171-supplement
cd /path/to/zf171-supplement/ZF171
bash scripts/check.sh --full
```

## Comparator

On Linux with Bubblewrap and user namespaces enabled, run the following command from `ZF171/formalization`.

```sh
lake comparator --config comparator.json
```

For Palomar preflight, select `ZF171` and enter the exact commit SHA. The project path is `ZF171/formalization` and its configuration is `ZF171/formalization/comparator.json`.

## Paper

From `ZF171/paper`, run `tectonic zf171.tex`, or run `pdflatex zf171.tex` twice. The transition-table appendix is generated from `data/zf171.tm` by `python3 scripts/check_table.py --write` from `ZF171`.
