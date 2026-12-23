#!/bin/sh
# Run with a populated Lake packages directory or specify MATHLIB_PACKAGES.
set -eu
cd "$(dirname "$0")"
packages=${MATHLIB_PACKAGES:-.lake/packages}
test -f "$packages/mathlib/Mathlib.lean" || { echo 'Run lake update and lake exe cache get first.' >&2; exit 1; }
test "$(git -C "$packages/mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
LEAN_PATH=$work
for lib in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$lib; done
export LEAN_PATH
lean --version
for module in Networks Phase Dominance RealGrowth Multiplicities Cone Assembly Consequences Main; do
  echo "Checking $module"
  lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
done
