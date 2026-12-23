#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="runs/$(cat runs/CURRENT)"
./gate.sh
(cd Lab && lake env lean Verify.lean) | tee "$out/verify.txt"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/verify.txt")" = 3
python3 check.py | tee "$out/examples.txt"
