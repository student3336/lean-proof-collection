#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean -DwarningAsError=true ErdosGraham261.lean | tee "$log"
lake env lean -DwarningAsError=true Erdos302LayerTwo.lean | tee -a "$log"
for theorem in ErdosGraham261.rational_seven_solutions ErdosGraham261.rational_arbitrarily_large_counts Erdos302LayerTwo.rational_upper Erdos302LayerTwo.rational_sharp Erdos302LayerTwo.rational_scaled_upper Erdos302LayerTwo.extremizer_sandwich; do
  grep -Fx "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log" >/dev/null
done
