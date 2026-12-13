# OpenTuring rename — implementation and validation

This source archive implements the rename throughout the project from `Turing` to
`OpenTuring`. It is based on
[`24c07e73233df256f67a9aa28ca9194d0b22bc9f`](https://github.com/jamesyc/OpenTuring/tree/24c07e73233df256f67a9aa28ca9194d0b22bc9f).
The work was kept uncommitted; no commit or push was made.

## Implemented changes

- Moved the complete library directory to `OpenTuring/`, including all 1,796
  Lean modules and its accompanying documentation and export script.
- Renamed the root Lake package, default target, library, module glob, manifest
  package name, project-owned namespaces, imports, qualified names, and quoted
  Lean names. There is no old-package alias or forwarding source tree.
- Updated all six consumers of the root library: B279, I0-387, I3-276, ZF155, ZF159,
  and ZF171. This includes their path dependency names, generated-source
  templates, Challenge/Solution/Audit sources, statement checks, and relevant
  documentation and metadata.
- Updated CI change routing, cache inputs, isolated consumer package generation,
  import and architecture checks, ownership and module-contract audits,
  workflows, benchmarks, examples, export scripts, and documentation links.
- Updated the fingerprint of B279's maintained published statement and shared
  declaration projections for the renamed sources. Removed the workflow that
  reconstructed the old Git baseline and its obsolete CLI
  switches. The equivalence proof remains part of the machine build.
- Made the contract-baseline builder use the checked-out revision's default
  `lake build` target. Made a complete module-contract audit reject an empty
  declaration report. Added an explicit check rejecting imports of the former
  project module root, even if stale compiled files are present.
- Updated ZF159's paper source and rebuilt its three-page PDF. Extracted text
  matches the previous paper after accounting for the project rename and PDF
  line wrapping.

The mathematical Mathlib namespace `Turing` is still used where it names
upstream APIs such as `Dir`, `Tape`, and `ListBlank`. Those names do not denote
this project's old library. References that previously resolved through the
old project namespace were explicitly qualified where needed. The renamed
project has no compatibility alias for its former namespace.

Relevant entry points: [root Lake configuration](lakefile.toml),
[library guide](OpenTuring/README.md),
[CI import checks](.github/ci/check_library.py),
[contract baseline builder](.github/audit/contract_baseline.py),
[contract audit driver](.github/audit/module_contracts.py), and
[B279 statement checker](B279/scripts/check_published_statement.py).

## Source and dependency integrity

- Compared all 11,073 tracked Lean source files against the base commit.
  After reversing the project-name substitutions and explicit qualifications
  of upstream Mathlib names, proof and executable bodies match the original
  sources. The additional Lean text change is the explanatory header of
  B279's maintained published-statement snapshot.
- All 1,802 files formerly under the library's old directory have corresponding
  files under `OpenTuring/`; the former directory is absent.
- All 31 machine data files and all 20 toolchain files are unchanged.
- Vendored proof sources are unchanged. Branding links in the vendor README
  were updated.
- The seven changed Lake manifests differ only in the renamed package name.
  Dependency revisions and relative dependency paths were preserved.
- `git diff --check` passed. The real Git index was left untouched.

Toolchain used for Lean verification:

| Component | Verified version/revision |
| --- | --- |
| Lean | 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

All nine fetched git dependencies matched their checked-in manifest pins.

## Completed verification

| Check | Result |
| --- | --- |
| Root `bash check.sh` | Passed; source checks for all 16 machine projects and repository checks |
| Root `bash check.sh` from a fresh source-only copy | Passed outside a Git worktree from a copy created without Git metadata or build caches |
| CI Python unit suite | 44 tests passed |
| Audit Python unit suite | 16 tests passed |
| Library import, layering, and caller checks | Passed for all 1,796 modules |
| Palomar source policy | Passed for all 11,073 Lean files |
| `lake build OpenTuring` | Passed, 6,319 Lake jobs; all 1,796 library modules compiled |
| Full namespace-ownership audit | Passed for public declarations and export aliases across all 1,796 modules |
| Full module-contract audit | Passed for all 1,796 components and 38,728 declarations, including export metadata and public axiom dependencies |
| Public Lean fixtures and benchmarks | All 203 passed in separate Lean processes (201 fixtures and 2 benchmarks) |
| Module-contract auditor fixtures | Passed |
| Namespace-ownership auditor fixtures | Positive and negative fixtures passed |
| Library export | Fresh export passed source checks |
| Six machine exports | Each fresh export passed its own source checker from the exported directory |
| Isolated consumers | Minimal, membership interpretation, and host-dependencies cases all passed clean and warm builds |

The isolated consumer commands were
`python3 .github/ci/check_consumers.py --group minimal --case run --dependency-cache "$PWD/.lake/packages"`
and
`python3 .github/ci/check_consumers.py --case membership-interpretation --case host-dependencies --dependency-cache "$PWD/.lake/packages"`.
Each used a fresh exported library, verified its expected compiled OpenTuring
module closure, and then passed a warm rerun. The membership-interpretation case
built the vendored Foundation dependency; the host-dependencies case checked
coexistence with the host package's selected Foundation and Mathlib.

The public fixture run launched a separate `lean -j1 -M2048 <file>` process for
each of the 203 fixtures/benchmarks. The Palomar source-policy checker was pinned
to commit `14aa8d6b3c2f14a8540605e37144560b9a00e7e7`, matching publication CI.

The full audit commands were
`lake env lean --run .github/audit/NamespaceOwnership.lean` and
`lake env python3 .github/audit/module_contracts.py`. The module-contract audit
checked the current source; a historical contract-report diff was not requested.

### Full machine checks

The command for each affected machine was `bash scripts/check.sh --full`,
run from that machine's directory on the pinned toolchain.

| Machine | Result |
| --- | --- |
| B279 | Passed; 3,971 Lake build jobs; Challenge, Solution, and PublishedStatementEquivalence compiled; audited 3,245 declarations across 272 proof modules |
| I0-387 | Passed; 4,473 Lake build jobs; independent decoder checked 15,103 source labels and 22,164 mapped edges; published claim axiom audit passed |
| I3-276 | Passed; 3,685 Lake build jobs including Challenge, Solution, and HaltGate; audited 1,331 declarations across 92 modules |
| ZF155 | Passed; 3,732 Lake build jobs; all 53 fresh axiom reports matched `docs/axioms.txt` |
| ZF159 | Passed; 3,734 Lake build jobs; all 17 fresh axiom reports matched |
| ZF171 | Passed; 3,812 Lake build jobs; all 29 fresh axiom reports matched; packed conversion and independent decoder graph checks passed |

The ZF full checks used an existing temporary directory in the workspace via
`TMPDIR`, because the execution environment has no `/tmp`. No source change
or omitted check was needed for that environment adjustment.

B279's `Berkeley_279.exactClaim` and
`Berkeley_279.nonhalting_iff_consistency` were each audited with exactly
`[propext, Classical.choice, Quot.sound]`.

I0-387's `I0_387.Standalone.i0Axiom` was audited with `[propext]`;
`I0_387.Standalone.haltingArithmetic` and `I0_387.Standalone.exactClaim`
were each audited with `[propext, Classical.choice, Quot.sound]`.

I3-276's `I3_276.exactClaim` and `I3_276.nonhalting_iff_consistency`
were each audited with `[propext, Classical.choice, Quot.sound]`.

Publication-routing checks used a separate temporary Git index representing the
whole rename. The dispatcher selected the public-library, contracts, and
ownership checks, all 203 public Lean fixtures/benchmarks, all 54 configured
consumer cases, and all 16 machine projects. Selection is distinct from
execution: only the isolated consumer cases listed above were actually
built in this session.

### Comparator limitation

Actual `lake comparator --config comparator.json` commands were attempted from
all six affected machine formalization directories, including attempts with an
existing workspace `TMPDIR`. Every attempt exited with status 1 during sandbox
startup, before declaration comparison or kernel replay, with:

```text
bwrap: Failed to mount tmpfs: No such file or directory
error: Child exited with 1
```

No Comparator verdict was produced. Comparator/NanoDa verification is therefore
not established by this session. The successful Lean builds, axiom audits,
independent decoder checks, and source checks above are separate completed
results. Comparator's required sandbox was not disabled or bypassed.

## Archive verification

The final archive contains 11,422 files: the 11,421 maintained repository files
after the rename, plus this report. Packaging verified every archived file's
bytes and Unix permissions against the working source, and the ZIP CRC check
passed. The obsolete source directory is absent, and all 1,796 renamed library
Lean modules are present.

Before packaging, a fresh copy of the 11,421 maintained source files was checked
outside a Git worktree. Its complete `bash check.sh` run passed without Git
history or pre-existing Lake/Python build caches. The report adds documentation
only; the archived source bytes were checked against that maintained source.

The ZIP contains the complete maintained repository source, including workflows,
tests, papers, vendored sources, notices, and this report. It excludes Git
administration data, downloaded dependency/build directories, and Python/Lean
build caches. It does not include compiled Lean artifacts.
