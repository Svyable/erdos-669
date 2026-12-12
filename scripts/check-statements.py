#!/usr/bin/env python3
"""QA controls for the Erdős 669 package.

Positive controls: Challenge.lean and Solution.lean carry identical
definition bodies and identical theorem signatures for the four claimed
variants; Solution.lean has no sorry / admit / native_decide / extra
axiom declarations.

Negative (falsifier) controls: the checker must reject a mutated
signature (choose denominator `k.choose 2` -> `k.choose 3`, and the
`k_two` boundary mutated to `k = 3`), a mutated definition body, and an
injected `sorry` — verified by self-test below, so a checker that
cannot fail is not shipped.

Boundary control: the exact `k_two` statement is at `k = 2` with
`n.choose 2` on both sides (not `<=`, not `k = 3`).

Guards are explicit `raise SystemExit`, never bare `assert`, so they
survive `python3 -O`.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

DEFS = [
    "linesWithPointsFor",
    "linesWithAtLeastPointsFor",
    "lineCountsAtLeast",
    "lineCountsExactly",
    "maxLinesAtLeast",
    "maxLinesExactly",
]
THEOREM_SIGS = [
    "theorem erdos_669.variants.exactly_le_atLeast (k n : ℕ) :\n"
    "    maxLinesExactly k n ≤ maxLinesAtLeast k n",
    "theorem erdos_669.variants.k_two (n : ℕ) :\n"
    "    maxLinesExactly 2 n = n.choose 2 ∧ maxLinesAtLeast 2 n = n.choose 2",
    "theorem erdos_669.variants.upper_bound (k n : ℕ) (hk : 2 ≤ k) :\n"
    "    (maxLinesAtLeast k n : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ)",
    "theorem erdos_669.variants.limit_le (k : ℕ) (hk : 2 ≤ k) (L : ℝ)",
]


def extract(text: str, name: str) -> str:
    """Return the normalized definition block for `name`."""
    pat = re.compile(
        r"^(?:noncomputable\s+)?def\s+" + re.escape(name) + r"\b.*?(?=^\S|\Z)",
        re.M | re.S,
    )
    m = pat.search(text)
    if not m:
        raise SystemExit(f"FAIL: definition {name} not found")
    return re.sub(r"\s+", " ", m.group(0)).strip()


def check(challenge: str, solution: str) -> list[str]:
    errors = []
    for name in DEFS:
        if extract(challenge, name) != extract(solution, name):
            errors.append(f"definition {name} differs Challenge vs Solution")
    for sig in THEOREM_SIGS:
        for label, text in [("Challenge", challenge), ("Solution", solution)]:
            if sig not in text:
                errors.append(f"{label}: exact signature '{sig[:60]}...' missing")
    code = re.sub(r"/-.*? -/", "", solution, flags=re.S)
    code = re.sub(r"/-.*?-/", "", solution, flags=re.S)
    code = re.sub(r"--.*", "", code)
    for bad in ["sorry", "admit", "native_decide", "\naxiom "]:
        if bad in code:
            errors.append(f"Solution: forbidden token '{bad.strip()}' present")
    return errors


def main() -> int:
    challenge = (ROOT / "Challenge.lean").read_text()
    solution = (ROOT / "Solution.lean").read_text()

    errors = check(challenge, solution)
    if errors:
        for e in errors:
            print("FAIL:", e)
        return 1
    print("OK: definitions + signatures match; no sorry/admit/native_decide/axiom")

    # Falsifier controls: mutations must be rejected.
    mut_denom = solution.replace("(k.choose 2 : ℝ)", "(k.choose 3 : ℝ)", 1)
    if not check(challenge, mut_denom):
        print("FAIL: falsifier control — mutated choose denominator accepted")
        return 1
    mut_k = solution.replace("maxLinesExactly 2 n = n.choose 2",
                               "maxLinesExactly 3 n = n.choose 2", 1)
    if not check(challenge, mut_k):
        print("FAIL: falsifier control — mutated k=2 boundary accepted")
        return 1
    mut_def = solution.replace("k ≤ (↑L ∩ S).ncard", "k < (↑L ∩ S).ncard", 1)
    if not check(challenge, mut_def):
        print("FAIL: falsifier control — mutated definition accepted")
        return 1
    mut_sorry = solution + "\ntheorem bogus : True := by sorry\n"
    if not check(challenge, mut_sorry):
        print("FAIL: falsifier control — sorry injection accepted")
        return 1
    print("OK: falsifier controls reject mutated denominator/k-boundary/definition/sorry")
    return 0


if __name__ == "__main__":
    sys.exit(main())
