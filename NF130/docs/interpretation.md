# External pure NF interpretation

The default Lake target does not import any of Gutin's original source code.
For the machine equivalence use [check-full.py](../scripts/check-full.py). It requires a local copy of R. Gutin's original
[Pure_NF_130.zip](https://github.com/wlad-svennik/notes/tree/b09ba648e2c780902baed22d7158aa87188dd950/nf-bb130).
Use the file itself, not a GitHub repository snapshot. SHA-256:
`3c6cbbe5f55b3f7faf7d7e50191357b029080ef1416c962bfa258e5ffe277138`.

From the OpenTuring root:

```sh
python3 -B NF130/scripts/check-full.py /path/to/Pure_NF_130.zip
```

This includes the core checks. It uses a temporary build directory and fails
on a missing or mismatched archive. To **retain** the external build after
checking the core, run the two steps explicitly instead:

```sh
bash NF130/scripts/check-partial.sh --lean
cd NF130/formalization
lake env python3 ../scripts/interpretation.py /absolute/path/to/Pure_NF_130.zip \
  --out /absolute/path/to/new-build-directory
```

Use a new, nonexistent output directory outside the checkout. The script
does not fetch the archive. It validates both the outer ZIP and its inner
proof ZIP, takes only the named term-model dependencies, and builds them
on Lean 4.36.0. The script narrows imports, adjusts proof tactics and splits
large modules to limit memory. This is a port, not a byte-for-byte rebuild
of the original 4.35.0 development. The upstream sources remain outside
this package. Do not commit generated files or build products.

## Why this closes the reverse implication

1. No numerical alarm supplies a model of NF **with urelements** satisfying
   adjunction infinity. This model alone is not a model of pure NF.
2. [Input](../adapter/NF130Bridge/Input.lean) translates comprehensions to
   the external cut interface and derives its Infinity requirement.
3. The external `NFUTerm` construction changes domains. It produces a model
   satisfying pure NF, not a proof that the old guarded membership relation
   was already an NF interpretation.
4. [Output](../adapter/NF130Bridge/Output.lean) transports stratification
   and satisfaction to OpenTuring's pure NF language.
   [Reverse](../adapter/NF130Bridge/Reverse.lean.in) concludes that no alarm
   implies NF consistency. Contraposition supplies the missing implication
   from pure NF refutation to the alarm.
5. [EndToEnd](../adapter/NF130Bridge/EndToEnd.lean.in) composes that equivalence
   with the actual machine's [calibration](../formalization/NF130/Calibration.lean).
   No transfer hypothesis is an argument of these final theorems.

The last two sources import upstream legacy Lean files. They are kept as
`.lean.in` templates and materialized byte-for-byte as `.lean` files in the
output directory, so the ordinary module build remains independent of them.
[interpretation.py](../scripts/interpretation.py) checks the types and axiom
reports of `NF130Bridge.generated_iff_refutable`, `NF130.halting_iff_refutable`
and `NF130.nonhalting_iff_consistent`. Its optional `--logic-only` flag skips
the two machine theorems and is not available in the full check.
