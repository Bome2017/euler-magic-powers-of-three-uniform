#!/usr/bin/env bash
# Verify against an already-built local checkout; no fetching or upstream edits.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
if [[ $# -ne 1 ]]; then
  echo "Usage: bash audit/verify.sh path-to-built-upstream-paper" >&2
  exit 2
fi
project=$1
cd "$project"
pin=18792c65c1a00793f457747d168fb4eef3dd5513
if [[ $(git rev-parse HEAD) != "$pin" ]] ||
   ! git diff --quiet HEAD -- Papers lean-toolchain lake-manifest.json lakefile.toml; then
  echo "Expected the paper sources and Lake configuration from $pin" >&2
  exit 1
fi
lake_path=$(lake env printenv LEAN_PATH)
out=$(mktemp -d "$repo/.lean-audit.XXXXXX")
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$lake_path"
for module in Separation TensorBridge; do
  lean -DwarningAsError=true -R "$repo/audit" -o "$out/$module.olean" "$repo/audit/$module.lean"
done
printf '%s\n' 'Verified EulerAudit.uniformEuler; axiom guard passed.'
