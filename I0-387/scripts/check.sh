#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --full ) ]]; then
  echo "Usage: bash scripts/check.sh [--full]" >&2
  exit 2
fi
python3 scripts/verify_machine.py
python3 scripts/verify_decoder.py
python3 scripts/verify_source.py

if [[ $# -eq 1 ]]; then
  cd formalization
  export LEAN_NUM_THREADS=1
  lake --fail-fast build +Challenge +Solution +I0_387.LiteralFacts
  lake env lean -j1 -M2560 Audit.lean
  lake env lean -j1 -M2560 ../scripts/check_boot.lean
  lake env lean --run ../scripts/dump_mapping.lean | python3 ../scripts/verify_decoder.py --mapped-rows
fi
