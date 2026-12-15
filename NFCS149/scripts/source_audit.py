#!/usr/bin/env python3
"""Check package pins, declared scope, and the new proof sources."""
from pathlib import Path
import json
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formalization"
if (FORMAL / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
    raise SystemExit("Unexpected toolchain")
config = tomllib.loads((FORMAL / "lakefile.toml").read_text())
if config["require"] != [{"name": "OpenTuring", "path": "../.."}]:
    raise SystemExit("The machine must consume the shared root package")
manifest = json.loads((FORMAL / "lake-manifest.json").read_text())
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
if mathlib["rev"] != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
    raise SystemExit("Unexpected Mathlib pin")
comparison = json.loads((FORMAL / "comparator.json").read_text())
if comparison["permitted_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
    raise SystemExit("Unexpected axiom allowlist")
if comparison["theorem_names"] != [
    "NFCS149.verified_prefix", "NFCS149.verified_source_search",
    "NFCS149.verified_calibration", "NFCS149.verified_nonhalting",
    "NFCS149.verified_positive_unprovability",
    "NFCS149.verified_internal_calibration",
    'NFCS149.verified_consistency_calibration',
    'NFCS149.verified_refutation_calibration',
    'NFCS149.verified_negative_unprovability',
    'NFCS149.verified_independence',
    'NFCS149.verified_consistent_extensions',
]:
    raise SystemExit("The comparison contract must match its eleven proved statements")
for entry in ("NFCS149.lean", "Challenge.lean", "Solution.lean", "Audit.lean"):
    if not (FORMAL / entry).is_file():
        raise SystemExit(f"Missing machine entry point: {entry}")
files = sorted(FORMAL.glob("*.lean"))
files += sorted((FORMAL / "NFCS149").rglob("*.lean"))
files += sorted((FORMAL / "tests").rglob("*.lean"))
for path in files:
    source = path.read_text()
    if not source.startswith("module\n"):
        raise SystemExit(f"Missing module header: {path}")
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:private\s+|public\s+)?axiom\s", source, re.M):
        raise SystemExit(f"Forbidden proof placeholder or trust extension: {path}")
    if "/workspace/" in source or "/tmp/" in source:
        raise SystemExit(f"Nonportable absolute path: {path}")
print(f"sources: {len(files)} Lean files; no placeholders, custom axioms, or native_decide")
print("scope: finite prefix, source search, standard and internal numerical calibration, exact NF+CS consistency calibration, negative unprovability under consistency, and two-sided independence and consistent extensions under arithmetic Sigma-One soundness")
