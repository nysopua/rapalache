#!/usr/bin/env bash
# Records what `quint` 0.35.1 of PATH says about the specs here, for ../modules.rs.
set -euo pipefail
cd "$(dirname "$0")"
rm -rf recorded && mkdir recorded
try() { # file, module, init, step, invariant
  local r=recorded/$1-$2-$3-$4${5:+-$5}
  quint compile --target=json --main="$2" --init="$3" --step="$4" ${5:+--invariant="($5)"} "$1.qnt" > "$r.json" 2> "$r.err" \
    && rm "$r.err" || rm "$r.json"
}
observe() { # module, observation...
  local m=$1 n=$2 r; shift
  [ $# = 1 ] || n=$n,not$2
  r=recorded/observe-$m-init-step-not$n
  quint compile --target=json --main="$m" --init=init --step=step --invariant="not(($1))${2:+,not(($2))}" observe.qnt > "$r.json" 2> "$r.err" \
    && rm "$r.err" || rm "$r.json"
}
for f in several broken first named mistake long observe; do
  quint parse --out="recorded/$f.parse.json" --source-map="recorded/$f.map.json" "$f.qnt"
  sed -i.bak "s|$PWD|@HERE@|g" "recorded/$f.map.json" && rm recorded/*.bak
  for m in $f $(sed -n 's/^module \([a-z]*\) {/\1/p' $f.qnt | grep -vx $f || true); do
    for names in "init step" "Init Next"; do
      try $f $m $names
      case $f in several) try $f $m $names small ;; first|broken) try $f $m $names zero ;; named) try $f $m $names safe ;; esac
    done
  done
done
for m in still other stuck grows last; do
  for o in high huge odd nope; do observe $m $o; done
  observe $m huge zero
  observe $m high odd
  observe $m high nope
done
