#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]]; then
  echo "usage: scripts/check-module.sh GrassmannDegreeOne/Module.lean" >&2
  exit 2
fi

# Keep local verification predictable: one Lean worker and a hard 2 GiB cap.
module_path="${1%.lean}"
output_path=".lake/build/lib/lean/${module_path}.olean"
mkdir -p "$(dirname "$output_path")"
exec lake env lean -j1 -M2048 -o "$output_path" "$1"
