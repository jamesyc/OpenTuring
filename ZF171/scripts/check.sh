#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --full ) ]]; then
  echo "Usage: bash scripts/check.sh [--full]" >&2
  exit 2
fi

python3 scripts/check_table.py
python3 scripts/audit_decoder.py
python3 scripts/build_challenge.py --check

if [[ $# -eq 1 ]]; then
  cd formalization
  lake build
  lake build +OpenTuring.Machine.Packed.BinaryTable
  lake env lean -j1 -M4096 ../scripts/PackedConversion.lean
  work=$(mktemp -d)
  trap 'rm -rf -- "$work"' EXIT
  lake env lean -j1 -M4096 Audit.lean | tee "$work/audit"
  diff -u ../docs/axioms.txt "$work/audit"
  if ! lake env lean -j1 -M4096 --run ../scripts/DecoderGraph.lean > "$work/graph"; then
    cat "$work/graph" >&2
    exit 1
  fi
  python3 -c '
import hashlib
import sys

digest = hashlib.sha256(sys.stdin.buffer.read()).hexdigest()
print(f"Lean decoder graph SHA-256 {digest}")
sys.exit(digest != "96224e55f1efbdd3d573ab12b9042b5ad5423ed256726906188047c45099bac9")
' < "$work/graph"
fi
