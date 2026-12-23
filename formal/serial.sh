#!/usr/bin/env bash
# Run with lake env bash serial.sh after fetching the pinned dependencies.
set -euo pipefail
cd "$(dirname "$0")"
dest=$PWD/.lake/build/lib/lean
mkdir -p "$dest"
export LEAN_PATH="$dest:${LEAN_PATH:-}"
mapfile -t modules < <(sed -n 's/^roots = \[\(.*\)\]$/\1/p' lakefile.toml | tr -d '" ' | tr ',' '\n')
[[ ${modules[0]} == Base && ${modules[-1]} == Audit ]]
for name in "${modules[@]}"; do
  echo "Checking $name"
  lean -j1 -s65536 -DwarningAsError=true -o "$dest/$name.olean" "$name.lean"
done
lean -j1 -s65536 ../check/ClosedAudit.lean
lean -j1 -s65536 ../check/Proofs.lean
