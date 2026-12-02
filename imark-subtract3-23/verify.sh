#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.19.0,"* ]]
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
export LEAN_PATH="$temp"
if grep -En '\b(sorry|admit|native_decide|axiom)\b' -- *.lean; then
  echo "Unexpected proof escape or declaration" >&2
  exit 1
fi
{
  lean -DwarningAsError=true -o "$temp/IMark323.olean" IMark323.lean
  lean -DwarningAsError=true -o "$temp/Table.olean" Table.lean
  lean -DwarningAsError=true Sharp.lean
} | tee "$temp/audit"
for name in convergence correct_from24 witness_values lower_bound sharp24; do
  grep -F "'IMark323.$name' depends on axioms: [" "$temp/audit" | awk '
    {
      sub(/^.*\[/,""); sub(/\].*$/,""); n=split($0,a,", ");
      for(i=1;i<=n;i++) if(a[i]!="propext" && a[i]!="Quot.sound" && a[i]!="Classical.choice") exit 1;
      count++
    }
    END {if(count!=1) exit 1}'
done
echo "All five headline declarations passed the axiom audit."
