#!/usr/bin/env bash
# Development check only: no assertion of complete calibration.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ $# == 1 && $1 != --lean ]]; then
  echo "Usage: bash scripts/check-partial.sh [--lean]" >&2
  exit 2
fi
python3 -B scripts/machine_data.py
python3 -B scripts/replay.py
python3 -B scripts/controller_certificate.py
python3 -B scripts/macro_certificate.py
python3 -B scripts/test_interpretation.py
if (( $# )); then
  cd formalization
  lake build NF130
  for client in tests/*Consumer.lean; do
    lake env lean -j1 -M2900 "$client"
  done
fi
