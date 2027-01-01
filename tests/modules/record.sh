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
observe() { # file, module, observation...
  local f=$1 m=$2 n=$3 r; shift 2
  [ $# = 1 ] || n=$n,not$2
  r=recorded/$f-$m-init-step-not$n
  quint compile --target=json --main="$m" --init=init --step=step --invariant="not(($1))${2:+,not(($2))}" $f.qnt > "$r.json" 2> "$r.err" \
    && rm "$r.err" || rm "$r.json"
}
for f in several broken first named mistake long repeat observe partly induct instance mixed passed assumes; do
  quint parse --out="recorded/$f.parse.json" --source-map="recorded/$f.map.json" "$f.qnt"
  quint typecheck --out="recorded/$f.typecheck.json" "$f.qnt"
  sed -i.bak "s|$PWD|@HERE@|g" "recorded/$f.map.json" && rm recorded/*.bak
  for m in $f $(sed -n 's/^module \([a-z]*\) {/\1/p' $f.qnt | grep -vx $f || true); do
    for names in "init step" "Init Next"; do
      case $f,$names in mixed,Init*|passed,Init*|assumes,Init*) continue ;; esac
      try $f $m $names
      case $f in several) try $f $m $names small ;; first|broken) try $f $m $names zero ;; named) try $f $m $names safe ;;
        repeat) for p in comes stays,comes back; do try $f $m $names "" $p; done ;;
        induct) for i in small Even Any Three Nope; do try $f $m $names $i; done ;;
        instance) for i in safe Good; do try $f $m $names $i; done ;;
        mixed|passed) try $f $m $names apart ;; assumes) for i in zero one; do try $f $m $names $i; done ;; esac
    done
  done
done
for m in still other stuck grows last; do
  for o in high huge odd nope; do observe observe $m $o; done
  observe observe $m huge zero
  observe observe $m high odd
  observe observe $m high nope
done
observe assumes unknown zero
for m in partly second; do
  for o in low high; do observe partly $m $o; done
  observe partly $m low high
done
