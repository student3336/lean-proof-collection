#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.19.0,"* ]]
if grep -En '\b(sorry|admit|native_decide|axiom)\b' -- Smooth.lean; then
  exit 1
fi
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
lean -DwarningAsError=true Smooth.lean | tee "$temp/audit"
for name in big_strong small_neutral literal_counterexample not_all_bispecial_separation; do
  grep -Fx "'SmoothBispecial.$name' depends on axioms: [propext, Quot.sound]" "$temp/audit" >/dev/null
done
echo "All four headline declarations passed the axiom audit."
