#!/bin/sh
# Run every verification script. Needs python3; check 02 also needs sympy (pip install sympy).
# Optional: pass the path of a downloaded b258219.txt (https://oeis.org/A258219/b258219.txt)
# to compare all 10,011 terms of that b-file.
set -e
cd "$(dirname "$0")"
PY="${PYTHON:-python3}"
"$PY" 01_brute_force.py 10
"$PY" 02_symbolic_identities.py
"$PY" 03_prefix_identities.py
if [ -n "$1" ]; then "$PY" 04_oeis_data.py --bfile258219 "$1"; else "$PY" 04_oeis_data.py; fi
"$PY" 05_nondecreasing_peaks.py 14
echo "ALL CHECKS PASSED"
