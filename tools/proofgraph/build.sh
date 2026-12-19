#!/usr/bin/env bash
# Run after scripts/verify.sh using the same pinned toolchain and build output.
set -euo pipefail
cd "$(dirname "$0")/../.."
out=${1:-docs/dependency-graph}
repo=${2:-}
sha=${3:-}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# Extract from the compiled declaration environment at trust level zero.
lake env lean --trust=0 tools/proofgraph/Extract.lean > "$work/rows.ndjson"
python3 tools/proofgraph/generate.py --project . --rows "$work/rows.ndjson" --out "$out" --repo "$repo" --sha "$sha"
node --check tools/proofgraph/web/explorer.js
python3 tools/proofgraph/check_site.py "$out"
