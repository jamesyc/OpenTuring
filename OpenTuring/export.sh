#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 2 ]]; then
  echo "Usage: bash OpenTuring/export.sh {--library|MACHINE} NEW_DIRECTORY" >&2
  exit 2
fi

machine="$1"
repo="$(cd "$(dirname "$0")/.." && pwd)"
destination="$2"
if [[ $machine != --library && ( $machine == */* || ! -f "$repo/$machine/formalization/lakefile.toml" ) ]]; then
  echo "No machine formalization found for $machine" >&2
  exit 2
fi
if [[ -e $destination || -L $destination ]]; then
  echo "Export destination already exists: $destination" >&2
  exit 2
fi

# Export the complete Lake packages, including sources imported by other modules
# of OpenTuring. Take the snapshot before creating the destination to avoid recursion.
sources=(LICENSE lakefile.toml lake-manifest.json lean-toolchain OpenTuring Vendor
  .github/ci .github/audit .github/tests .github/benchmarks)
if [[ $machine != --library ]]; then
  sources+=("$machine/README.md" "$machine/formalization")
  for directory in data docs licenses paper provenance scripts; do
    if [[ -d "$repo/$machine/$directory" ]]; then
      sources+=("$machine/$directory")
    fi
  done
fi
archive=$(python3 -c 'import tempfile; f = tempfile.NamedTemporaryFile(delete=False); print(f.name); f.close()')
stage=""
cleanup() {
  rm -f -- "$archive"
  if [[ -n $stage ]]; then
    rm -rf -- "$stage"
  fi
}
trap cleanup EXIT
# The publication planner and its routing tests require the full machine inventory.
COPYFILE_DISABLE=1 tar --no-xattrs -cf "$archive" -C "$repo" \
  --exclude=.github/ci/publication.py --exclude=.github/ci/tests/test_ci.py --exclude=.github/ci/tests/test_distribution.py \
  --exclude=.git --exclude=.lake --exclude=__pycache__ --exclude=.DS_Store \
  --exclude='*.olean' --exclude='*.olean.*' --exclude='*.ilean' --exclude='*.trace' \
  --exclude='*.ir' --exclude='*.ir.*' \
  "${sources[@]}"
# Use a sibling stage so the destination appears in one rename after preparation.
destination="${destination%/}"
stage=$(mktemp -d -- "$(dirname -- "$destination")/.openturing-export.XXXXXXXX")
tar -xf "$archive" -C "$stage"
if [[ $OSTYPE == darwin* ]]; then
  # BSD mv lacks the no-target-directory option. Never nest a staged export.
  python3 - "$stage" "$destination" <<'PYTHON'
import os, sys
source, target = sys.argv[1:]
if not os.path.lexists(target):
    os.rename(source, target)
PYTHON
else
  mv -T --no-clobber -- "$stage" "$destination"
fi
if [[ -d $stage ]]; then
  echo "Export destination appeared during preparation: $destination" >&2
  exit 2
fi
stage=""
