#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ ! -d Lab/.lake/packages ] && [ -d ../../Lab/.lake/packages ]; then
  mkdir -p Lab/.lake
  ln -s ../../../../Lab/.lake/packages Lab/.lake/packages
fi
./gate.sh
(cd Lab && lake env lean ../Verify.lean) > runs/checks/verification.txt
cat runs/checks/verification.txt
