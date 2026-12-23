"""Rebuild the proof, audit the dependencies, and exercise the separate solver."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = {
    "Thompson.conjugacyClassSquare", "Thompson.classOfType",
    "Thompson.theorem1", "Thompson.theorem1_explicit", "Thompson.classSquare_205",
    "Thompson.hasType_iff_conjugate", "Thompson.type_exists", "Thompson.HasType.unique",
    "Thompson.rules", "Thompson.merge", "Thompson.reduction"
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, capture=False):
    print("+", *args, flush=True)
    result = subprocess.run(args, cwd=ROOT, text=True, encoding="utf-8", check=True,
                            stdout=subprocess.PIPE if capture else None)
    if capture:
        print(result.stdout, end="", flush=True)
    return result.stdout


def audit(report):
    found = set()
    for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report):
        names = {x.strip() for x in deps.split(",") if x.strip()}
        if names - ALLOWED:
            raise SystemExit(f"Unexpected dependencies of {name} {names - ALLOWED}")
        found.add(name)
    if found != EXPECTED:
        raise SystemExit(f"Audit theorem list mismatch {found ^ EXPECTED}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clean", action="store_true", help="discard the local Lake build cache first")
    args = parser.parse_args()
    os.environ["LEAN_ABORT_ON_PANIC"] = "1"
    if args.clean:
        run("lake", "clean")
    run("lake", "build")
    audit(run("lake", "env", "lean", "Audit.lean", capture=True))
    run("lake", "env", "lean", "--run", "Replay.lean")
    run(sys.executable, "certs/generate.py", "--check")
    run(sys.executable, "certs/check.py")
    run(sys.executable, "scripts/emit.py", "--check")
    run(sys.executable, "-m", "unittest", "discover", "-s", "certs", "-v")
    print("All checks passed.")


if __name__ == "__main__":
    main()
