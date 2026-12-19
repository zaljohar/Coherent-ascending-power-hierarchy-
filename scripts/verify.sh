#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification .lake/build/lib/lean/StrictHomogeneity
while IFS= read -r f; do
  echo "Checking $f"
  lake env lean --trust=0 -o ".lake/build/lib/lean/StrictHomogeneity/$f.olean" "StrictHomogeneity/$f.lean" 2>&1 | tee "verification/$f.log"
done < scripts/modules.txt
lake env lean --trust=0 -o .lake/build/lib/lean/StrictHomogeneity.olean StrictHomogeneity.lean
lake env lean --trust=0 FinalAudit.lean 2>&1 | tee verification/FinalAudit.log
python3 scripts/audit.py
