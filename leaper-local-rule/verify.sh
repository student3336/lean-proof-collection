#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $(lean --version) != *'version 4.19.0,'* ]]; then
  echo 'Use Lean 4.19.0 from lean-toolchain.' >&2; exit 1
fi
mkdir -p build
export LEAN_PATH="$PWD/build"
audit=$(
  for f in LocalRule WallWitness WallData WallCertificate; do
    lean -j1 -DwarningAsError=true -o "build/$f.olean" "$f.lean" || exit
  done
)
printf '%s\n' "$audit"
for thm in Leaper.finiteStrip_iff LeaperWall.failure_at_p_minus_a_minus_one LeaperWall.no_absolute_wall_cutoff; do
  grep -F "'$thm'" <<<"$audit" >/dev/null
done
while IFS= read -r row; do
  if [[ "$row" == *"does not depend on any axioms"* ]]; then continue; fi
  [[ "$row" == *"depends on axioms: ["* ]] || exit 1
  names=${row#*axioms: [}
  names=${names%]}
  IFS=', ' read -r -a arr <<<"$names"
  for n in "${arr[@]}"; do
    case "$n" in propext|Classical.choice|Quot.sound|'') ;; *) echo "Unexpected axiom $n" >&2; exit 1 ;; esac
  done
done <<<"$audit"
