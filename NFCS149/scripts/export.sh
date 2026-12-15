#!/usr/bin/env bash
set -euo pipefail
exec bash "$(dirname "$0")/../../OpenTuring/export.sh" NFCS149 "$@"
