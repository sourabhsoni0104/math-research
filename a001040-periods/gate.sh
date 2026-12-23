#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")"
RUN="runs/$(cat runs/CURRENT)"
fail() { echo "GATE FAIL: $1" | tee "$RUN/gate.txt"; exit 1; }

sha256sum -c "$RUN/statement.sha256" >/dev/null 2>&1 || fail "Statement.lean was modified"
grep -rnwE 'sorry|admit|native_decide|implemented_by|extern' Lab/Lab && fail "forbidden keyword"
grep -rnE '^[[:space:]]*(axiom|set_option[[:space:]]+debug)' Lab/Lab && fail "axiom or debug option"

(cd Lab && lake build Lab.Statement Lab.Main) > "$RUN/build.log" 2>&1 || fail "build failed, see build.log"

cat > Lab/Check.lean <<'EOF'
import Lab.Main
#print axioms Lab.main_theorem
example : Lab.Conjecture ∨ ¬ Lab.Conjecture := by
  first | exact Or.inl Lab.main_theorem | exact Or.inr Lab.main_theorem
EOF
out=$(cd Lab && lake env lean Check.lean 2>&1); echo "$out" > "$RUN/axioms.txt"
echo "$out" | grep -qi error && fail "main_theorem doesn't prove the frozen statement (see axioms.txt)"

flat=$(echo "$out" | tr '\n' ' ')
if echo "$flat" | grep -q "does not depend on any axioms"; then
  :
elif echo "$flat" | grep -q "depends on axioms:"; then
  list=$(echo "$flat" | sed -n 's/.*depends on axioms: \[\([^]]*\)\].*/\1/p' | tr ',' '\n' | tr -d ' ')
  [ -n "$list" ] || fail "could not parse axiom list (see axioms.txt)"
  for a in $list; do
    case "$a" in propext|Classical.choice|Quot.sound) ;; *) fail "disallowed axiom: $a";; esac
  done
else
  fail "unexpected #print axioms output (see axioms.txt)"
fi
echo "GATE PASS" | tee "$RUN/gate.txt"
