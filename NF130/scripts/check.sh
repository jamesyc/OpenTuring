#!/usr/bin/env bash
# The reverse bridge needs the separately distributed source archive (check-full.py).
set -euo pipefail
script_dir="$(dirname "$0")"
if [[ $# -eq 0 ]]; then
  exec bash "$script_dir/check-partial.sh"
elif [[ $# -eq 1 && $1 == --full ]]; then
  echo "NF130: checking the self-contained Lean core, not the external reverse bridge."
  exec bash "$script_dir/check-partial.sh" --lean
fi
echo "Usage: bash scripts/check.sh [--full]" >&2
exit 2
