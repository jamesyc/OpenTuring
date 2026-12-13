#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --full ) ]]; then
  echo "Usage: bash scripts/check.sh [--full]" >&2
  exit 2
fi

python3 -B scripts/generate.py
python3 -B scripts/replay.py
if [[ $# -eq 1 ]]; then
  cd formalization
  lake build
  audit=$(mktemp)
  trap 'rm -f -- "$audit"' EXIT
  lake env lean -M4096 Audit.lean | tee "$audit"
  diff -u ../docs/axioms.txt "$audit"
fi
