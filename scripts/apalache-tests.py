#!/usr/bin/env python3
"""Runs the integration tests of Apalache with rapalache, and compares the exit codes.

  apalache-tests.py RAPALACHE APALACHE_DIR SOURCE_DIR CACHE_DIR

The tests and their exit codes come from test/tla/cli-integration-tests.md in the source of Apalache.
Apalache turns the TLA+ files into the JSON that rapalache reads, so this needs Java.
The last line of the output has the counts. Only the exit codes are compared, not the messages.
"""
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

# Options that say how to work or what to write, not what to check.
IGNORED = ("--out-dir --run-dir --debug --write-intermediate --smt-solver --features --discard-disabled --enable-stats "
           "--smtprof --profiling --output-traces --smt-encoding").split()


def read_tests(path):
    """(command, arguments, expected exit code or None, files to write before) for each `check` and `simulate` in the file."""
    lines, tests, i, files = open(path).read().split("\n"), [], 0, {}
    while i < len(lines):
        found = re.match(r"^\$ (.*apalache-mc (check|simulate) .*)", lines[i])
        if found:
            line, code = found.group(1), None
            while line.endswith("\\"):
                i += 1
                line = line[:-1] + lines[i].lstrip("> ")
            for l in lines[i + 1:]:
                if l.startswith(("```", "$ ")):
                    break
                if k := re.search(r"EXITCODE: (OK|ERROR \((\d+)\))", l):
                    code = int(k.group(2) or 0)
            # The part before a pipe or a redirection.
            own = re.split(r"\s(?:\||;|&&|2>|>)\s*", line[line.index("apalache-mc"):])[0]
            tests.append((found.group(2), shlex.split(own)[2:], code, files))
        elif lines[i].startswith("```"):
            files = {}
        elif found := re.match(r"^\$ printf '%s\\n' '([^']*)' > (\.?[\w-]+\.\w+)$", lines[i]):
            files[found.group(2)] = found.group(1) + "\n"
        i += 1
    return tests


def main():
    rapalache, apalache, source, cache = map(os.path.abspath, sys.argv[1:5])
    if not shutil.which("java"):
        sys.exit("java is not in PATH")
    specs = source + "/test/tla"
    # Another version of Apalache or of its tests needs other files.
    cache += f"/{os.path.basename(apalache)}-{os.path.basename(source)}"
    os.makedirs(cache, exist_ok=True)
    tests = read_tests(specs + "/cli-integration-tests.md")

    def spec_of(args):
        files = [a for a in args if not a.startswith("--")]
        return files[-1] if files else None

    def json_of(spec):
        return f"{cache}/{spec.replace('/', '_')}.json"

    def convert(spec):
        if not os.path.exists(json_of(spec)):
            part = json_of(spec)[:-5] + ".part.json"
            r = subprocess.run([f"{apalache}/bin/apalache-mc", "typecheck", f"--out-dir={cache}/out", f"--output={part}", spec],
                               cwd=specs, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                               env={**os.environ, "JVM_ARGS": "-Xmx1500m"})
            # A conversion that stopped halfway can leave a part of the file.
            if r.returncode == 0:
                os.rename(part, json_of(spec))

    def run(test):
        command, args, expected, files = test
        spec = spec_of(args)
        if not spec or not os.path.exists(json_of(spec)):
            return "not converted", ""
        options = [a for a in args if a.startswith("--") and a.split("=")[0] not in IGNORED and "cvc5" not in a]
        with tempfile.TemporaryDirectory() as own:
            # The tests of configuration files write them next to the specs.
            for name in os.listdir(specs) if files else []:
                os.symlink(f"{specs}/{name}", f"{own}/{name}")
            for name, text in files.items():
                with open(f"{own}/{name}", "x") as f:
                    f.write(text)
            try:
                r = subprocess.run([rapalache, command, "--quiet", *options, json_of(spec)],
                                   cwd=own if files else specs, capture_output=True, text=True, timeout=60)
            except subprocess.TimeoutExpired:
                return "no answer in time", ""
        why = r.stderr.strip().split("\n")[0][:150]
        # First, because the exit code is also that of a mistake in the input, which some tests expect.
        if "Unknown option" in why or "Expected the command" in why:
            return "no such option", why
        if r.returncode == expected:
            return "same", why
        if r.returncode == 75:
            return "not supported", why
        return "different", f"{expected} expected, {r.returncode} found. {why}"

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(convert, sorted({s for _, args, *_ in tests if (s := spec_of(args))})))
        results = list(pool.map(run, tests))
    for (command, args, *_), (kind, why) in zip(tests, results):
        if kind != "same":
            print(f"{kind:18}{command} {shlex.join(args)[:110]}  {why}")
    count = Counter(kind for kind, _ in results)
    kinds = ["same", "not supported", "no such option", "different", "not converted", "no answer in time"]
    print(f"{len(tests)} tests; " + ", ".join(f"{count[k]} {k}" for k in kinds))


main()
