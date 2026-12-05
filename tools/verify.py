"""Compile the two universal statements and replay the exact finite checks."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"


def main():
    revision = subprocess.check_output(
        ["git", "-C", str(ROOT / ".lake/packages/mathlib"), "rev-parse", "HEAD"],
        text=True,
    ).strip()
    if revision != MATHLIB:
        raise SystemExit(f"Unexpected mathlib revision {revision}")
    result = subprocess.run(
        ["lake", "env", "lean", "Sun51.lean"], cwd=ROOT, encoding="utf-8",
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for part in ("ii", "iii"):
        theorem = f"Sun51.sun_conj_5_1_{part}"
        expected = f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in result.stdout.splitlines():
            raise SystemExit(f"Missing standard axiom report for {theorem}")
    for script, args in (("audit_num", ["301"]), ("check_blocks", []), ("check_lean_route", [])):
        subprocess.run([sys.executable, "-I", "-X", "utf8", f"tools/{script}.py", *args],
                       cwd=ROOT, check=True)
    print("Both Lean theorems and all three finite checks passed.")


if __name__ == "__main__":
    main()
