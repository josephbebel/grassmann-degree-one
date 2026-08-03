#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "usage: scripts/check-module.sh GrassmannDegreeOne/Module.lean" >&2
  exit 2
fi

# Keep local verification predictable: one Lean worker and a hard 2 GiB cap.
exec lake env lean -j1 -M2048 "$1"
