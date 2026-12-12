/-
  Erdős Problem 669 — counting variants
  (`exactly_le_atLeast`, `k_two`, `upper_bound`, `limit_le`).

  Label: unconditional classical formalization, proved from first
  principles in this file — not new mathematics, not a novel
  resolution, not conditional, not a reduction. The
  Burr–Grünbaum–Sloane asymptotics for `k = 3` and the main limit
  questions are not claimed.

  Provenance: google-deepmind/formal-conjectures `main` 9c07ad10
  (fetched live 2026-12-12) states `k_two`, `upper_bound` and
  `limit_le` in `FormalConjectures/ErdosProblems/669.lean` as `sorry`
  with no `formal_proof` link; `exactly_le_atLeast` is already proved
  upstream there and is reproved here by the same subset argument.
  A Palomar registry scan on 2026-12-12 found no entry for problem
  669. The definitions below are copied verbatim from
  formal-conjectures / FormalConjecturesForMathlib (Apache License
  2.0); everything else is original to this package. No
  `native_decide`, no extra axioms.

  Proof outline (pair counting).
  * Each line through at least `k` points of an `n`-point set `S` owns
    the `C(m, 2) ≥ C(k, 2)` two-element subsets of its `m` points in
    `S`. Distinct lines own disjoint families of pairs, because two
    distinct points determine a unique affine line
    (`span_pair_eq_of_mem`). All pairs lie among the `C(n, 2)` pairs
    of `S`. Hence `F_k(n) · C(k, 2) ≤ C(n, 2)`, which is
    `upper_bound`; with `c = 1` in place of `C(k, 2)` (each counted
    line contains its defining pair) it also bounds every count by
    `C(n, 2)`, so the `sSup` defining `F_k(n)` is attained.
  * `exactly_le_atLeast`: lines through exactly `k` points are lines
    through at least `k` points.
  * `k_two`: the pair count gives `F_2(n), f_2(n) ≤ C(n, 2)`, and the
    parabola points `(i, i²)`, `i < n`, attain it: no three are
    collinear (a line meets `y = x²` in at most two points, by the
    variance identity), so its pair lines are `C(n, 2)` distinct
    lines each containing exactly two of the points.
  * `limit_le`: `F_k(n)/n² ≤ (n-1)/(n·k·(k-1)) ≤ 1/(k·(k-1))`
    pointwise for `n ≥ 1`, so any limit `L` is at most
    `1/(k·(k-1))`.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Basic

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

/--
The set of lines in $\mathbb{R}^2$ containing exactly $k$ points from a given set $S$.

Only lines through two distinct points of $S$ are considered, so a line with fewer than two
points of $S$ is never counted.
(Verbatim from FormalConjecturesForMathlib/Geometry/2d.lean, Apache-2.0.)
-/
noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

end EuclideanGeometry

open Filter
open scoped Topology EuclideanGeometry

namespace Erdos669

/--
The set of lines in $\mathbb{R}^2$ containing at least $k$ points of $S$. It is the analogue of
`EuclideanGeometry.linesWithPointsFor`, which asks for exactly $k$ points. Only lines spanned by two
distinct points of $S$ are counted, so the definition is meant for $k \geq 2$.
(Verbatim from formal-conjectures 669.lean, Apache-2.0.)
-/
noncomputable def linesWithAtLeastPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | k ≤ (↑L ∩ S).ncard }

/--
The set of numbers of distinct lines through at least $k$ points, taken over all sets of $n$
points in $\mathbb{R}^2$.
(Verbatim from formal-conjectures 669.lean, Apache-2.0.)
-/
noncomputable def lineCountsAtLeast (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset ℝ², S.card = n ∧ (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard = m}

/--
The set of numbers of distinct lines through exactly $k$ points, taken over all sets of $n$
points in $\mathbb{R}^2$.
(Verbatim from formal-conjectures 669.lean, Apache-2.0.)
-/
noncomputable def lineCountsExactly (k n : ℕ) : Set ℕ :=
  {m | ∃ S : Finset ℝ², S.card = n ∧
    (EuclideanGeometry.linesWithPointsFor k (S : Set ℝ²)).ncard = m}

/--
$F_k(n)$: the largest number of distinct lines passing through at least $k$ of the points, over
all sets of $n$ points in $\mathbb{R}^2$. This is the least $m$ such that any $n$ points have at
most $m$ such lines.
(Verbatim from formal-conjectures 669.lean, Apache-2.0.)
-/
noncomputable def maxLinesAtLeast (k n : ℕ) : ℕ :=
  sSup (lineCountsAtLeast k n)

/--
$f_k(n)$: the largest number of distinct lines passing through exactly $k$ of the points, over
all sets of $n$ points in $\mathbb{R}^2$. This is the least $m$ such that any $n$ points have at
most $m$ such lines.
(Verbatim from formal-conjectures 669.lean, Apache-2.0.)
-/
noncomputable def maxLinesExactly (k n : ℕ) : ℕ :=
  sSup (lineCountsExactly k n)

/-! ### Membership in the two line sets -/

private lemma mem_linesWithAtLeastPointsFor {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} :
    L ∈ linesWithAtLeastPointsFor k S ↔
      (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = L) ∧
        k ≤ (↑L ∩ S).ncard := by
  simp only [linesWithAtLeastPointsFor, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩
    exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩
    exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩

private lemma mem_linesWithPointsFor {k : ℕ} {S : Set ℝ²}
    {L : AffineSubspace ℝ ℝ²} :
    L ∈ EuclideanGeometry.linesWithPointsFor k S ↔
      (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = L) ∧
        (↑L ∩ S).ncard = k := by
  simp only [EuclideanGeometry.linesWithPointsFor, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩
    exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩
  · rintro ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩
    exact ⟨⟨p, hp, q, hq, hpq, rfl⟩, hk⟩

/-- A line spanned by two distinct points is spanned by any two distinct
points on it: two points determine the line. -/
private lemma span_pair_eq_of_mem {L : AffineSubspace ℝ ℝ²} {a b p q : ℝ²}
    (hL : affineSpan ℝ {a, b} = L) (hab : a ≠ b)
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    affineSpan ℝ {p, q} = L := by
  have hfin : ∀ {x y : ℝ²}, x ≠ y →
      Module.finrank ℝ (affineSpan ℝ {x, y}).direction = 1 := by
    intro x y hxy
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  refine (AffineSubspace.eq_iff_direction_eq_of_mem
    (left_mem_affineSpan_pair ℝ p q) hp).mpr ?_
  refine Submodule.eq_of_le_of_finrank_eq
    (AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)) ?_
  rw [hfin hpq, ← hL, hfin hab]

open scoped Classical

/-! ### Pair counting

Each counted line owns the 2-element subsets of its points in `S`; distinct
lines own disjoint families of pairs (two points determine the line), and
all pairs lie in the `C(|S|, 2)` pairs of `S`. -/

private lemma card_mul_le_choose (S : Finset ℝ²)
    (𝒟 : Finset (AffineSubspace ℝ ℝ²)) (c : ℕ)
    (hdet : ∀ L ∈ 𝒟, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = L)
    (hc : ∀ L ∈ 𝒟, c ≤ ((S.filter (· ∈ L)).powersetCard 2).card) :
    𝒟.card * c ≤ S.card.choose 2 := by
  classical
  set A : AffineSubspace ℝ ℝ² → Finset (Finset ℝ²) :=
    fun L => (S.filter (· ∈ L)).powersetCard 2 with hA
  have hdisj : (𝒟 : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint A := by
    intro L hL M hM hLM
    rw [Function.onFun, Finset.disjoint_left]
    intro t htL htM
    simp only [hA, Finset.mem_powersetCard] at htL htM
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp htL.2
    have hpL : p ∈ L := (Finset.mem_filter.mp (htL.1 (by simp))).2
    have hqL : q ∈ L := (Finset.mem_filter.mp (htL.1 (by simp))).2
    have hpM : p ∈ M := (Finset.mem_filter.mp (htM.1 (by simp))).2
    have hqM : q ∈ M := (Finset.mem_filter.mp (htM.1 (by simp))).2
    obtain ⟨a, -, b, -, hab, hspanL⟩ := hdet L (Finset.mem_coe.mp hL)
    obtain ⟨a', -, b', -, hab', hspanM⟩ := hdet M (Finset.mem_coe.mp hM)
    exact hLM ((span_pair_eq_of_mem hspanL hab hpL hqL hpq).symm.trans
      (span_pair_eq_of_mem hspanM hab' hpM hqM hpq))
  have hsub : 𝒟.biUnion A ⊆ S.powersetCard 2 := by
    rw [Finset.biUnion_subset]
    intro L _ t ht
    simp only [hA, Finset.mem_powersetCard] at ht ⊢
    exact ⟨fun x hx => (Finset.mem_filter.mp (ht.1 hx)).1, ht.2⟩
  calc 𝒟.card * c = ∑ _L ∈ 𝒟, c := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ L ∈ 𝒟, (A L).card := Finset.sum_le_sum hc
    _ = (𝒟.biUnion A).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.powersetCard 2).card := Finset.card_le_card hsub
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

/-- The points of `S` on `L`, counted as a finset filter, match the
`ncard` of the set intersection in the definitions. -/
private lemma filter_card_eq_ncard (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    (S.filter (· ∈ L)).card = (↑L ∩ (S : Set ℝ²)).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.mem_filter, Set.mem_inter_iff, SetLike.mem_coe]
  exact and_comm

/-- Finiteness of the at-least line set: every counted line is spanned by a
pair of points of `S`. (Same argument as upstream.) -/
private lemma linesWithAtLeastPointsFor_finite (k : ℕ) (S : Finset ℝ²) :
    (linesWithAtLeastPointsFor k (S : Set ℝ²)).Finite := by
  refine ((S.finite_toSet.prod S.finite_toSet).image
    (fun pq : ℝ² × ℝ² => affineSpan ℝ {pq.1, pq.2})).subset ?_
  intro L hL
  obtain ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩ := mem_linesWithAtLeastPointsFor.mp hL
  exact ⟨(p, q), Set.mk_mem_prod hp hq, rfl⟩

/-- For a fixed `n`-point set, the at-least-`k` line count times `C(k, 2)`
is at most `C(n, 2)` (for `k ≥ 2`), and the count itself is at most
`C(n, 2)` for every `k` (each counted line contains its defining pair). -/
private lemma ncard_linesWithAtLeast_mul_le (k : ℕ) (S : Finset ℝ²) :
    (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard * k.choose 2 ≤
      S.card.choose 2 ∧
    (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard ≤ S.card.choose 2 := by
  classical
  set 𝒟 := (linesWithAtLeastPointsFor_finite k S).toFinset with h𝒟
  have hcard : 𝒟.card = (linesWithAtLeastPointsFor k (S : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ (linesWithAtLeastPointsFor_finite k S)).symm
  have hdet : ∀ L ∈ 𝒟, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = L := by
    intro L hL
    rw [h𝒟, Set.Finite.mem_toFinset] at hL
    obtain ⟨⟨p, hp, q, hq, hpq, hspan⟩, -⟩ := mem_linesWithAtLeastPointsFor.mp hL
    exact ⟨p, Finset.mem_coe.mp hp, q, Finset.mem_coe.mp hq, hpq, hspan⟩
  have hfilter : ∀ L ∈ 𝒟, k ≤ (S.filter (· ∈ L)).card ∧
      2 ≤ (S.filter (· ∈ L)).card := by
    intro L hL
    rw [h𝒟, Set.Finite.mem_toFinset] at hL
    obtain ⟨⟨p, hp, q, hq, hpq, hspan⟩, hk⟩ := mem_linesWithAtLeastPointsFor.mp hL
    refine ⟨by rw [filter_card_eq_ncard]; exact hk, ?_⟩
    have hsub : ({p, q} : Finset ℝ²) ⊆ S.filter (· ∈ L) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨Finset.mem_coe.mp hp, hspan ▸ left_mem_affineSpan_pair ℝ x q⟩
      · exact ⟨Finset.mem_coe.mp hq, hspan ▸ right_mem_affineSpan_pair ℝ p x⟩
    calc 2 = ({p, q} : Finset ℝ²).card := (Finset.card_pair hpq).symm
      _ ≤ (S.filter (· ∈ L)).card := Finset.card_le_card hsub
  constructor
  · rw [← hcard]
    refine card_mul_le_choose S 𝒟 _ hdet (fun L hL => ?_)
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 (hfilter L hL).1
  · rw [← hcard, ← mul_one 𝒟.card]
    refine card_mul_le_choose S 𝒟 1 hdet (fun L hL => ?_)
    rw [Finset.card_powersetCard]
    have h2 := (hfilter L hL).2
    have : (2 : ℕ).choose 2 ≤ (S.filter (· ∈ L)).card.choose 2 :=
      Nat.choose_le_choose 2 h2
    simpa using this

/-! ### Bounds and attainment for the maxima -/

/-- Points on the parabola `y = x²`: no three are collinear, so this set
attains `C(n, 2)` lines through exactly (hence at least) two of its points. -/
private noncomputable def parabolaPt (i : ℕ) : ℝ² := !₂[(i : ℝ), (i : ℝ) ^ 2]

private lemma parabolaPt_injective : Function.Injective parabolaPt := by
  intro i j h
  have h0 := congrArg (fun x : ℝ² => x 0) h
  simp [parabolaPt] at h0
  exact_mod_cast h0

private lemma parabolaPt_not_mem_span {i j r : ℕ} (_hij : i ≠ j)
    (h : parabolaPt r ∈ affineSpan ℝ {parabolaPt i, parabolaPt j}) :
    r = i ∨ r = j := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨t, ht⟩ := h
  have h0 : (1 - t) * (i : ℝ) + t * (j : ℝ) = (r : ℝ) := by
    have h0 := congrArg (fun x : ℝ² => x 0) ht
    simpa [parabolaPt, AffineMap.lineMap_apply_module] using h0
  have h1 : (1 - t) * (i : ℝ) ^ 2 + t * (j : ℝ) ^ 2 = (r : ℝ) ^ 2 := by
    have h1 := congrArg (fun x : ℝ² => x 1) ht
    simpa [parabolaPt, AffineMap.lineMap_apply_module] using h1
  have key : ((r : ℝ) - i) * ((r : ℝ) - j) = 0 := by
    have e : ((r : ℝ) - i) * ((r : ℝ) - j) =
        (r : ℝ) ^ 2 - ((i : ℝ) + j) * (r : ℝ) + i * j := by ring
    rw [e, ← h1, ← h0]; ring
  rcases mul_eq_zero.mp key with h | h
  · left
    have : (r : ℝ) = i := by linarith
    exact_mod_cast this
  · right
    have : (r : ℝ) = j := by linarith
    exact_mod_cast this

private noncomputable def parabolaSet (n : ℕ) : Finset ℝ² :=
  (Finset.range n).image parabolaPt

private lemma parabolaSet_card (n : ℕ) : (parabolaSet n).card = n := by
  rw [parabolaSet, Finset.card_image_of_injOn
    (fun i _ j _ h => parabolaPt_injective h), Finset.card_range]

/-- The parabola set has exactly `C(n, 2)` lines through at least two of
its points, and exactly `C(n, 2)` through exactly two. -/
private lemma parabolaSet_counts (n : ℕ) :
    (linesWithAtLeastPointsFor 2 (parabolaSet n : Set ℝ²)).ncard = n.choose 2 ∧
    (EuclideanGeometry.linesWithPointsFor 2 (parabolaSet n : Set ℝ²)).ncard =
      n.choose 2 := by
  classical
  -- The pair lines, as a finset.
  set pairs := (parabolaSet n).powersetCard 2 with hpairs
  set 𝒟 : Finset (AffineSubspace ℝ ℝ²) :=
    pairs.image (fun t : Finset ℝ² => affineSpan ℝ (t : Set ℝ²)) with h𝒟
  have h𝒟card : 𝒟.card = n.choose 2 := by
    rw [h𝒟, Finset.card_image_of_injOn, hpairs, Finset.card_powersetCard,
      parabolaSet_card]
    intro t ht u hu htu
    simp only [Finset.mem_coe, hpairs, Finset.mem_powersetCard] at ht hu
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp ht.2
    obtain ⟨p', q', hpq', rfl⟩ := Finset.card_eq_two.mp hu.2
    -- p, q, p', q' are parabola points; the line through p, q contains
    -- p' and q', so {p', q'} ⊆ {p, q}, and both have card 2.
    have hpS : p ∈ parabolaSet n := ht.1 (by simp)
    have hqS : q ∈ parabolaSet n := ht.1 (by simp)
    have hp'S : p' ∈ parabolaSet n := hu.1 (by simp)
    have hq'S : q' ∈ parabolaSet n := hu.1 (by simp)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hpS
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hqS
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hp'S
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hq'S
    have hij : i ≠ j := fun h => hpq (by rw [h])
    have hi'j' : i' ≠ j' := fun h => hpq' (by rw [h])
    simp only [Finset.coe_insert, Finset.coe_singleton] at htu
    have hmem : ∀ r : ℕ, parabolaPt r ∈
        affineSpan ℝ {parabolaPt i, parabolaPt j} → r = i ∨ r = j :=
      fun r hr => parabolaPt_not_mem_span hij hr
    have hi' : i' = i ∨ i' = j := hmem i' (by
      rw [htu]; exact left_mem_affineSpan_pair ℝ _ _)
    have hj' : j' = i ∨ j' = j := hmem j' (by
      rw [htu]; exact right_mem_affineSpan_pair ℝ _ _)
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · exact absurd rfl hi'j'
    · rfl
    · simp [Finset.pair_comm]
    · exact absurd rfl hi'j'
  -- Both line sets equal 𝒟 as sets.
  have hAtLeast : linesWithAtLeastPointsFor 2 (parabolaSet n : Set ℝ²) =
      (𝒟 : Set (AffineSubspace ℝ ℝ²)) := by
    ext L
    constructor
    · intro hL
      obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := mem_linesWithAtLeastPointsFor.mp hL
      rw [Finset.mem_coe, h𝒟, Finset.mem_image]
      refine ⟨{p, q}, ?_, ?_⟩
      · rw [hpairs, Finset.mem_powersetCard]
        exact ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;>
          exact Finset.mem_coe.mp (by assumption), Finset.card_pair hpq⟩
      · simp
    · intro hL
      rw [Finset.mem_coe, h𝒟, Finset.mem_image] at hL
      obtain ⟨t, ht, rfl⟩ := hL
      rw [hpairs, Finset.mem_powersetCard] at ht
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp ht.2
      have hp : p ∈ parabolaSet n := ht.1 (by simp)
      have hq : q ∈ parabolaSet n := ht.1 (by simp)
      rw [mem_linesWithAtLeastPointsFor]
      refine ⟨⟨p, Finset.mem_coe.mpr hp, q, Finset.mem_coe.mpr hq, hpq, by simp⟩, ?_⟩
      have hsub : ({p, q} : Set ℝ²) ⊆
          ↑(affineSpan ℝ (({p, q} : Finset ℝ²) : Set ℝ²)) ∩
            (parabolaSet n : Set ℝ²) := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        constructor
        · rcases hx with rfl | rfl
          · exact subset_affineSpan ℝ _ (by simp)
          · exact subset_affineSpan ℝ _ (by simp)
        · rcases hx with rfl | rfl
          · exact Finset.mem_coe.mpr hp
          · exact Finset.mem_coe.mpr hq
      calc 2 = ({p, q} : Set ℝ²).ncard := (Set.ncard_pair hpq).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hExactly : EuclideanGeometry.linesWithPointsFor 2
        (parabolaSet n : Set ℝ²) = (𝒟 : Set (AffineSubspace ℝ ℝ²)) := by
    ext L
    constructor
    · intro hL
      obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩ := mem_linesWithPointsFor.mp hL
      rw [Finset.mem_coe, h𝒟, Finset.mem_image]
      refine ⟨{p, q}, ?_, ?_⟩
      · rw [hpairs, Finset.mem_powersetCard]
        exact ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;>
          exact Finset.mem_coe.mp (by assumption), Finset.card_pair hpq⟩
      · simp
    · intro hL
      rw [Finset.mem_coe, h𝒟, Finset.mem_image] at hL
      obtain ⟨t, ht, rfl⟩ := hL
      rw [hpairs, Finset.mem_powersetCard] at ht
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp ht.2
      have hp : p ∈ parabolaSet n := ht.1 (by simp)
      have hq : q ∈ parabolaSet n := ht.1 (by simp)
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      have hij : i ≠ j := fun h => hpq (by rw [h])
      rw [mem_linesWithPointsFor]
      refine ⟨⟨parabolaPt i, Finset.mem_coe.mpr hp,
        parabolaPt j, Finset.mem_coe.mpr hq, hpq, by simp⟩, ?_⟩
      -- The line meets the parabola set in exactly {pt i, pt j}.
      have hset : ↑(affineSpan ℝ (({parabolaPt i, parabolaPt j} : Finset ℝ²) :
            Set ℝ²)) ∩ (parabolaSet n : Set ℝ²) =
          {parabolaPt i, parabolaPt j} := by
        ext x
        constructor
        · rintro ⟨hxL, hxS⟩
          obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hxS)
          simp only [Finset.coe_insert, Finset.coe_singleton] at hxL
          rcases parabolaPt_not_mem_span hij hxL with rfl | rfl <;> simp
        · intro hx
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          constructor
          · rcases hx with rfl | rfl
            · exact subset_affineSpan ℝ _ (by simp)
            · exact subset_affineSpan ℝ _ (by simp)
          · rcases hx with rfl | rfl
            · exact Finset.mem_coe.mpr hp
            · exact Finset.mem_coe.mpr hq
      rw [hset, Set.ncard_pair hpq]
  constructor
  · rw [hAtLeast, Set.ncard_coe_finset, h𝒟card]
  · rw [hExactly, Set.ncard_coe_finset, h𝒟card]

/-- Every element of `lineCountsAtLeast k n` is at most `C(n, 2)`, and the
set is nonempty (the parabola set is a witness), so the `sSup` is attained
and bounded by the same pair count. -/
private lemma maxLinesAtLeast_mem_and_le (k n : ℕ) :
    maxLinesAtLeast k n ∈ lineCountsAtLeast k n ∧
    maxLinesAtLeast k n ≤ n.choose 2 ∧
    maxLinesAtLeast k n * k.choose 2 ≤ n.choose 2 := by
  have hbound : ∀ m ∈ lineCountsAtLeast k n, m ≤ n.choose 2 ∧
      m * k.choose 2 ≤ n.choose 2 := by
    rintro m ⟨S, hS, rfl⟩
    have h := ncard_linesWithAtLeast_mul_le k S
    rw [hS] at h
    exact ⟨h.2, h.1⟩
  have hne : (lineCountsAtLeast k n).Nonempty :=
    ⟨_, parabolaSet n, parabolaSet_card n, rfl⟩
  have hfin : (lineCountsAtLeast k n).Finite :=
    (Set.finite_Iic (n.choose 2)).subset (fun m hm => (hbound m hm).1)
  have hmem : maxLinesAtLeast k n ∈ lineCountsAtLeast k n :=
    hne.csSup_mem hfin
  exact ⟨hmem, (hbound _ hmem).1, (hbound _ hmem).2⟩

private lemma lineCountsAtLeast_bddAbove (k n : ℕ) :
    BddAbove (lineCountsAtLeast k n) :=
  ⟨n.choose 2, by
    rintro m ⟨S, hS, rfl⟩
    have h := (ncard_linesWithAtLeast_mul_le k S).2
    rwa [hS] at h⟩

/-! ### The claimed variants -/

theorem erdos_669.variants.exactly_le_atLeast (k n : ℕ) :
    maxLinesExactly k n ≤ maxLinesAtLeast k n := by
  refine csSup_le' ?_
  rintro _ ⟨S, hS, rfl⟩
  have hsub : EuclideanGeometry.linesWithPointsFor k (S : Set ℝ²) ⊆
      linesWithAtLeastPointsFor k (S : Set ℝ²) := by
    intro L hL
    obtain ⟨hdet, hk⟩ := mem_linesWithPointsFor.mp hL
    exact mem_linesWithAtLeastPointsFor.mpr ⟨hdet, hk.ge⟩
  exact le_csSup_of_le (lineCountsAtLeast_bddAbove k n) ⟨S, hS, rfl⟩
    (Set.ncard_le_ncard hsub (linesWithAtLeastPointsFor_finite k S))

theorem erdos_669.variants.upper_bound (k n : ℕ) (hk : 2 ≤ k) :
    (maxLinesAtLeast k n : ℝ) ≤ (n.choose 2 : ℝ) / (k.choose 2 : ℝ) := by
  have h := (maxLinesAtLeast_mem_and_le k n).2.2
  have hkpos : (0 : ℝ) < k.choose 2 := by
    exact_mod_cast Nat.choose_pos hk
  rw [le_div_iff₀ hkpos]
  exact_mod_cast h

theorem erdos_669.variants.k_two (n : ℕ) :
    maxLinesExactly 2 n = n.choose 2 ∧ maxLinesAtLeast 2 n = n.choose 2 := by
  have hcounts := parabolaSet_counts n
  have hle_atLeast : maxLinesAtLeast 2 n ≤ n.choose 2 :=
    (maxLinesAtLeast_mem_and_le 2 n).2.1
  have hge_atLeast : n.choose 2 ≤ maxLinesAtLeast 2 n :=
    le_csSup (lineCountsAtLeast_bddAbove 2 n)
      ⟨parabolaSet n, parabolaSet_card n, hcounts.1⟩
  have hle_exactly : maxLinesExactly 2 n ≤ n.choose 2 :=
    (erdos_669.variants.exactly_le_atLeast 2 n).trans hle_atLeast
  have hge_exactly : n.choose 2 ≤ maxLinesExactly 2 n := by
    refine le_csSup ?_ ⟨parabolaSet n, parabolaSet_card n, hcounts.2⟩
    refine ⟨n.choose 2, ?_⟩
    rintro m ⟨S, hS, rfl⟩
    have hsub : EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²) ⊆
        linesWithAtLeastPointsFor 2 (S : Set ℝ²) := by
      intro L hL
      obtain ⟨hdet, hk⟩ := mem_linesWithPointsFor.mp hL
      exact mem_linesWithAtLeastPointsFor.mpr ⟨hdet, hk.ge⟩
    calc (EuclideanGeometry.linesWithPointsFor 2 (S : Set ℝ²)).ncard
        ≤ (linesWithAtLeastPointsFor 2 (S : Set ℝ²)).ncard :=
          Set.ncard_le_ncard hsub (linesWithAtLeastPointsFor_finite 2 S)
      _ ≤ S.card.choose 2 := (ncard_linesWithAtLeast_mul_le 2 S).2
      _ = n.choose 2 := by rw [hS]
  exact ⟨le_antisymm hle_exactly hge_exactly, le_antisymm hle_atLeast hge_atLeast⟩

theorem erdos_669.variants.limit_le (k : ℕ) (hk : 2 ≤ k) (L : ℝ)
    (hL : Tendsto (fun n : ℕ => (maxLinesAtLeast k n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 L)) :
    L ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := by
  refine le_of_tendsto_of_tendsto hL tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hupper := erdos_669.variants.upper_bound k n hk
  rw [Nat.cast_choose_two, Nat.cast_choose_two] at hupper
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkk : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by positivity
  have hnn : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hnn]
  rw [le_div_iff₀ (show (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) / 2 by positivity)] at hupper
  have hle : (maxLinesAtLeast k n : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ≤
      (n : ℝ) * ((n : ℝ) - 1) := by linarith [hupper]
  have hle2 : (maxLinesAtLeast k n : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ≤
      (n : ℝ) ^ 2 := hle.trans (by nlinarith)
  rw [show (1 / ((k : ℝ) * ((k : ℝ) - 1))) * (n : ℝ) ^ 2 =
      (n : ℝ) ^ 2 / ((k : ℝ) * ((k : ℝ) - 1)) by ring]
  exact (le_div_iff₀ hkk).mpr hle2

end Erdos669

#print axioms Erdos669.erdos_669.variants.exactly_le_atLeast
#print axioms Erdos669.erdos_669.variants.k_two
#print axioms Erdos669.erdos_669.variants.upper_bound
#print axioms Erdos669.erdos_669.variants.limit_le
