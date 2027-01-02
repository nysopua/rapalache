#!/usr/bin/env bash
# Checks everything that can show a wrong answer of rapalache. Takes about two minutes after the first build.
#   scripts/verify.sh [--count=N] [--seed=N] [--mutants] [--goals [--no-mutants]] [--apalache=path/to/apalache-mc] [--stlaplus=path/to/apalache-mc]
# It gets Quint for the random specs in Quint, so it needs npm.
#   --goals measures the goals in goals.json, the mutants among them. It also gets Apalache and the examples of Quint, so it needs git and Java.
#   --stlaplus takes the port of Apalache without Java (https://github.com/vjeux/stlaplus). It is fast, so it tries more specs, but only the original decides:
#   with --apalache as well, each spec with a difference is tried again there. Without it, a difference is an error.
#   With --no-mutants, it leaves them to GitHub, which tries them for each pull request in less time.
set -euo pipefail
cd "$(dirname "$0")/.."
count=3000 seed=$RANDOM mutants= goals= apalache= stlaplus= without=()
for a in "$@"; do
  case $a in
    --count=*) count=${a#*=} ;;
    --seed=*) seed=${a#*=} ;;
    --mutants) mutants=1 ;;
    --goals) goals=1 ;;
    --no-mutants) without=(--no-mutants) ;;
    --apalache=*) apalache=${a#*=} ;;
    --stlaplus=*) stlaplus=${a#*=} ;;
    *) echo "unknown option $a" >&2; exit 2 ;;
  esac
done

features=()
if [ -z "${Z3_LIBRARY_PATH_OVERRIDE:-}" ]; then
  if [ "$(uname -s)" = Linux ]; then
    # The official wheel has the library. Unlike the GitHub releases, PyPI can be reached from most sandboxes.
    lib=$PWD/target/z3-5.5.0
    if [ ! -e "$lib/libz3.so" ]; then
      tmp=$(mktemp -d)
      python3 -m pip download -q --no-deps --only-binary=:all: -d "$tmp" z3-solver==5.5.0
      mkdir -p "$lib"
      python3 -I -c 'import sys, zipfile, glob
z = zipfile.ZipFile(glob.glob(sys.argv[1] + "/*.whl")[0])
n = next(n for n in z.namelist() if n.rsplit("/", 1)[-1].startswith("libz3.so"))
open(sys.argv[2] + "/libz3.so", "wb").write(z.read(n))' "$tmp" "$lib"
      ln -sf libz3.so "$lib/libz3.so.5.5"
    fi
    export Z3_LIBRARY_PATH_OVERRIDE=$lib LD_LIBRARY_PATH=$lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}
  else
    features=(--features gh-release)
  fi
fi

echo "== build and tests"
cargo build --release ${features[@]+"${features[@]}"}
cargo test --release ${features[@]+"${features[@]}"}
cargo build --release -p checks
cargo test --release -p checks --bin goals --bin mutants
target/release/mutants --compile ${features[@]+"${features[@]}"}
read -r version commit apa_version apa_commit < <(target/release/goals --pins)
tools=$PWD/target/quint-$version quint=$PWD/target/quint-$version/node_modules/.bin/quint
[ -e "$quint" ] || npm install --silent --no-fund --no-audit --prefix "$tools" "@informalsystems/quint@$version"
echo "== $(((count + 249) / 250)) files of random specs in Quint, and $(((count + 99) / 100)) ways to put modules together, from seed $seed"
target/release/fuzz --count=$(((count + 249) / 250)) --seed="$seed" --quint="$quint"
target/release/fuzz --count=$(((count + 99) / 100)) --seed="$seed" --modules="$quint"
if [ -n "$goals" ]; then
  examples=$PWD/target/examples-$commit
  apa=$PWD/target/apalache-$apa_version apa_source=$PWD/target/apalache-source-$apa_commit
  # A download that stopped halfway would give fewer examples or tests.
  get() { # directory, repository, commit
    if [ "$(git -C "$1" rev-parse HEAD 2>&1)" != "$3" ] || [ -n "$(git -C "$1" status --porcelain)" ]; then
      rm -rf "$1"
      git init -q "$1"
      git -C "$1" fetch -q --depth 1 "https://github.com/$2.git" "$3"
      git -C "$1" checkout -q FETCH_HEAD
    fi
  }
  get "$examples" informalsystems/quint "$commit"
  get "$apa_source" apalache-mc/apalache "$apa_commit"
  if [ ! -e "$apa" ]; then
    tmp=$(mktemp -d -p target)
    curl -fsSL "https://github.com/apalache-mc/apalache/releases/download/v$apa_version/apalache.tgz" | tar xz -C "$tmp"
    mv "$tmp/apalache" "$apa"
    rmdir "$tmp"
  fi
  PATH=${quint%/*}:$PATH target/release/goals --count="$count" --seed="$seed" --examples="$examples/examples" \
    --apalache="$apa" --apalache-source="$apa_source" ${without[@]+"${without[@]}"} \
    -- --quint="$quint" ${features[@]+"${features[@]}"}
  mutants=
else
  echo "== $count random specs from seed $seed"
  target/release/fuzz --count="$count" --seed="$seed" --keep=target/fuzz
fi
if [ -n "$apalache" ]; then
  echo "== 40 random specs against Apalache"
  target/release/fuzz --count=40 --seed="$seed" --keep=target/fuzz --apalache="$apalache"
fi
if [ -n "$stlaplus" ]; then
  echo "== 320 random specs against stlaplus"
  code=0
  found=$(target/release/fuzz --count=320 --seed="$seed" --keep=target/fuzz --apalache="$stlaplus") || code=$?
  echo "$found"
  # 1 is for differences. All else, such as a crash or too few answers, says that the run itself failed.
  [ "$code" -le 1 ] || exit 1
  if [ "$code" = 1 ]; then
    if [ -z "$apalache" ]; then
      echo "only the original Apalache decides: run this again with --seed=$seed --stlaplus=$stlaplus --apalache=path/to/apalache-mc" >&2
      exit 1
    fi
    echo "== the specs with a difference against Apalache"
    seeds=$(sed -n 's/^seed \([0-9]*\): .*/\1/p' <<< "$found") open=
    for s in $seeds; do
      # This also fails if the original has no answer.
      target/release/fuzz --count=1 --seed="$s" --keep=target/fuzz --apalache="$apalache" || open="$open $s"
    done
    [ -n "$seeds" ] && [ -z "$open" ] || { echo "the original Apalache does not agree with rapalache, for the seeds$open" >&2; exit 1; }
    echo "only stlaplus differs, for the seeds" $seeds
  fi
fi
if [ -n "$mutants" ]; then
  echo "== mistakes on purpose"
  target/release/mutants --quint="$quint" ${features[@]+"${features[@]}"}
fi
echo "== all checks passed"
