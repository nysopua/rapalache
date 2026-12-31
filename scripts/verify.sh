#!/usr/bin/env bash
# Checks everything that can show a wrong answer of rapalache. Takes about a minute after the first build.
#   scripts/verify.sh [--count=N] [--seed=N] [--mutants] [--goals] [--apalache=path/to/apalache-mc]
#   --goals measures the goals in goals.json, the mutants among them. It gets Quint and its examples, so it needs npm and git.
set -euo pipefail
cd "$(dirname "$0")/.."
count=3000 seed=$RANDOM mutants= goals= apalache=
for a in "$@"; do
  case $a in
    --count=*) count=${a#*=} ;;
    --seed=*) seed=${a#*=} ;;
    --mutants) mutants=1 ;;
    --goals) goals=1 ;;
    --apalache=*) apalache=${a#*=} ;;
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
cargo test --release -p checks --bin goals
if [ -n "$goals" ]; then
  read -r version commit < <(target/release/goals --pins)
  tools=$PWD/target/quint-$version examples=$PWD/target/examples-$commit
  [ -e "$tools/node_modules/.bin/quint" ] || npm install --silent --no-fund --no-audit --prefix "$tools" "@informalsystems/quint@$version"
  # A download that stopped halfway would give fewer examples.
  if [ "$(git -C "$examples" rev-parse HEAD 2>&1)" != "$commit" ] || [ -n "$(git -C "$examples" status --porcelain)" ]; then
    rm -rf "$examples"
    git init -q "$examples"
    git -C "$examples" fetch -q --depth 1 https://github.com/informalsystems/quint.git "$commit"
    git -C "$examples" checkout -q FETCH_HEAD
  fi
  PATH=$tools/node_modules/.bin:$PATH target/release/goals --count="$count" --seed="$seed" --examples="$examples/examples" \
    ${features[@]+-- "${features[@]}"}
  mutants=
else
  echo "== $count random specs from seed $seed"
  target/release/fuzz --count="$count" --seed="$seed" --keep=target/fuzz
fi
if [ -n "$apalache" ]; then
  echo "== 40 random specs against Apalache"
  target/release/fuzz --count=40 --seed="$seed" --keep=target/fuzz --apalache="$apalache"
fi
if [ -n "$mutants" ]; then
  echo "== mistakes on purpose"
  target/release/mutants ${features[@]+"${features[@]}"}
fi
echo "== all checks passed"
