#!/usr/bin/env bash
# Records what `quint` 0.35.1 of PATH says about the specs here, for ../modules.rs.
set -euo pipefail
cd "$(dirname "$0")"
rm -rf recorded && mkdir recorded
try() { # file, module, init, step, invariant, temporal property
  local r=recorded/$1-$2-$3-$4${5:+-$5}${6:+-$6}
  quint compile --target=json --main="$2" --init="$3" --step="$4" ${5:+--invariant="($5)"} ${6:+--temporal="$6"} "$1.qnt" > "$r.json" 2> "$r.err" \
    && rm "$r.err" || rm "$r.json"
}
for f in several broken first named mistake long repeat induct instance; do
  quint parse --out="recorded/$f.parse.json" --source-map="recorded/$f.map.json" "$f.qnt"
  sed -i.bak "s|$PWD|@HERE@|g" "recorded/$f.map.json" && rm recorded/*.bak
  for m in $f $(sed -n 's/^module \([a-z]*\) {/\1/p' $f.qnt | grep -vx $f || true); do
    for names in "init step" "Init Next"; do
      try $f $m $names
      case $f in several) try $f $m $names small ;; first|broken) try $f $m $names zero ;; named) try $f $m $names safe ;;
        repeat) for p in comes stays,comes back; do try $f $m $names "" $p; done ;;
        induct) for i in small Even Any Three Nope; do try $f $m $names $i; done ;;
        instance) for i in safe Good; do try $f $m $names $i; done ;; esac
    done
  done
done
