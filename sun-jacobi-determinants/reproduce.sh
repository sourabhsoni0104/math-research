#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p scratch
python3 certificate.py | tee scratch/cert.txt
diff -u evidence/cert.txt scratch/cert.txt
grep -Fq "def table : ℕ := $(cat scratch/table)" Lab/Lab/Certificate.lean
echo "Packed inverse matches the Lean source."
./gate.sh
cat runs/checks/axioms.txt
"${CXX:-c++}" -std=c++17 -O3 direct.cpp -o scratch/direct
./scratch/direct | tee scratch/direct.txt
diff -u evidence/direct.txt scratch/direct.txt
echo "Independent determinant check passed."
