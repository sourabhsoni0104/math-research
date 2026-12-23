#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
./gate.sh
(cd Lab && lake env lean ../Verify.lean) | tee runs/checks/verification.txt
for name in stanley Lab.five; do
  grep -Fq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" runs/checks/verification.txt
done
echo "Source formulation and companion theorem verified."
