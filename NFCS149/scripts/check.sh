#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -gt 1 || ( $# -eq 1 && $1 != --full ) ]]; then
  echo "Usage: bash scripts/check.sh [--full]" >&2
  exit 2
fi
python3 scripts/machine_data.py
python3 scripts/replay.py
python3 scripts/controller_certificate.py
python3 scripts/macro_certificate.py
python3 scripts/source_audit.py
if [[ $# -eq 1 ]]; then
  cd formalization
  lake build NFCS149 Challenge Solution Audit
  # These are clients of public modules, not imports of the proof targets.
  for client in tests/*Consumer.lean; do
    lake env lean -j1 -M2048 "$client"
  done
  work=$(mktemp -d audit.XXXXXXXX)
  trap 'rm -rf -- "$work"' EXIT
  lake env lean -j1 -M3072 Audit.lean | tee "$work/audit"
  diff -u ../docs/axioms.txt "$work/audit"
fi
