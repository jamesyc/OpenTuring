# Reproducing B279

From the repository root, run the source checks with Python 3 and Bash.

```sh
bash check.sh B279
```

The checks compare the standalone Challenge with its source definitions, the
558 literal rows with their packed encoding, and the 877-operation emitter
with its graph. They replay the 72,604-step startup, check the 282-to-279
quotient, and compare all 7,332 ordered decoder sites with their reference
digest. The Lean build verifies execution at every decoder site.

The statement snapshot in
[PublishedStatement.lean](../formalization/Berkeley_279/PublishedStatement.lean)
and its shared declaration projections use an OpenTuring rename baseline.
`python3 B279/scripts/check_published_statement.py --check` verifies their
fingerprints from the repository root. The checker no longer accepts a baseline
from an earlier checkout or regenerates the snapshot with `--write`.
The namespace rename leaves the mathematical predicates intact;
[PublishedStatementEquivalence.lean](../formalization/Berkeley_279/PublishedStatementEquivalence.lean)
contains the equality and transport proofs connecting them to the live statement.
When deliberately editing these predicates, review those proofs and the source
diff before updating the fingerprints. The fingerprint check is a source check;
the Lean build and Comparator remain separate verification steps below.

## Build, audit and compare

Install the pinned Lean 4.36.0 toolchain. From the repository root run

```sh
(cd B279/formalization && lake exe cache get)
bash check.sh B279 --full
(cd B279/formalization && lake comparator --config comparator.json)
```

The Mathlib cache download is optional. Lake resolves OpenTuring and the pinned
Foundation package from the repository. The full check builds Challenge and
Solution and runs [Audit.lean](../formalization/Audit.lean). Comparator checks
both published theorems against [Challenge.lean](../formalization/Challenge.lean)
in a separate environment. The configuration also compares six definitions,
including the machine, halting sentence, Berkeley axiom and arithmetic
soundness predicate. The permitted Lean axioms are `propext`,
`Classical.choice` and `Quot.sound`.

The historical decoder-sharing revision had a standalone Lean 4.36.0 build on
Linux ARM64. The axiom audit checked 3,566 declarations across 275 project and library
modules. Comparator matched both theorems and all six configured definitions.
NanoDa and Lean’s kernel accepted the same Solution export (SHA-256
`569a4ad12fe969fa2f38ae9ebb21f4054468fbcf582e8c23b7ae1a83e260305f`).
Replay peaked at 1.69 GiB under a 4 GiB limit with swap disabled.
These results refer to the export identified above.

## Standalone build

Choose a new destination. The export includes the machine, its two data
files, OpenTuring, Foundation, pinned Lake manifests and dependency notices.

```sh
bash B279/scripts/export.sh /tmp/b279-export
cd /tmp/b279-export/B279
bash scripts/check.sh --full
(cd formalization && lake comparator --config comparator.json)
```
