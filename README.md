# Erdős Problem 669, counting variants

**Label: unconditional classical formalization, proved from first
principles — not new mathematics, not a novel resolution, not
conditional, not a reduction.** Registry-formalization row only. The
Burr–Grünbaum–Sloane asymptotics for `k = 3` and the main limit
questions (parts i/ii) are **not claimed**.

`F_k(n)` (`maxLinesAtLeast`) is the largest number of distinct lines
through at least `k` of `n` points in `ℝ²`, and `f_k(n)`
(`maxLinesExactly`) the same with exactly `k` (definitions and
statements verbatim from google-deepmind/formal-conjectures
`FormalConjectures/ErdosProblems/669.lean` and
`FormalConjecturesForMathlib/Geometry/2d.lean`, main `9c07ad10`,
fetched live 2026-12-12, Apache-2.0). This package proves, in Lean 4 /
Mathlib `v4.33.1`:

| Theorem | Statement |
|---|---|
| `Erdos669.erdos_669.variants.exactly_le_atLeast` | `f_k(n) ≤ F_k(n)` |
| `Erdos669.erdos_669.variants.k_two` | `f_2(n) = F_2(n) = C(n,2)` |
| `Erdos669.erdos_669.variants.upper_bound` | `F_k(n) ≤ C(n,2)/C(k,2)` for `k ≥ 2` |
| `Erdos669.erdos_669.variants.limit_le` | any limit `L` of `F_k(n)/n²` satisfies `L ≤ 1/(k(k-1))` |

Provenance: at `9c07ad10`, formal-conjectures states `k_two`,
`upper_bound` and `limit_le` as `sorry` with no `formal_proof` link,
while `exactly_le_atLeast` is already proved upstream (reproved here
by the same subset argument). A Palomar registry scan on 2026-12-12
found no entry for problem 669. No proof was ported for the three
`sorry` variants; `Solution.lean` is original.

## Proof

Pair counting. Each line through at least `k` points of an `n`-point
set `S` owns the `C(m,2) ≥ C(k,2)` two-element subsets of its `m`
points in `S`. Distinct lines own disjoint families of pairs, because
two distinct points determine a unique affine line. All pairs lie
among the `C(n,2)` pairs of `S`, so `F_k(n)·C(k,2) ≤ C(n,2)`
(`upper_bound`). With `1` in place of `C(k,2)` (each counted line
contains its defining pair) the same count bounds every line count by
`C(n,2)`, so the `sSup` defining `F_k(n)` is attained.
`exactly_le_atLeast` is the subset relation between the two line sets.
For `k_two`, the parabola points `(i, i²)`, `i < n`, attain `C(n,2)`:
no three are collinear (a line meets `y = x²` in at most two points),
so its pair lines are `C(n,2)` distinct lines each containing exactly
two of the points. `limit_le` follows from
`F_k(n)/n² ≤ (n-1)/(n·k·(k-1)) ≤ 1/(k·(k-1))` for `n ≥ 1`.

No `native_decide`, no extra axioms.

## Verify

```bash
lake exe cache get
lake build
lake env lean Solution.lean   # prints the axiom audit
python3 scripts/check-statements.py
python3 -O scripts/check-statements.py
```

CI builds both modules, requires each theorem to depend only on
`propext`, `Classical.choice`, `Quot.sound`, and runs statement
checks with falsifier controls (mutated choose denominator, mutated
`k = 2` boundary, mutated definition, injected `sorry` must all be
rejected). `Challenge.lean` carries the comparator `sorry`s by
design; the solution path has none.

Submission to Palomar and any upstream formal-conjectures PR are
Sven's per-action decisions; nothing here has been submitted.

## License

Apache License 2.0 — see `LICENSE`. Attribution and license scope
for copied/ported material: see `NOTICE.md`.
