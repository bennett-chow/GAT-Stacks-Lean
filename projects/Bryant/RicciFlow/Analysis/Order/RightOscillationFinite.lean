/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Right jumps under a one-sided modulus

A real function `D` on a real time subset `I` with a one-sided modulus
`D s ≤ D t + ω (t - s)` for `s ≤ t` can only jump upward. This file records:

* with the square-root modulus, only finitely many points have a right jump of size at least
  `c > 0` between two points of `I`, in a compact subset of `I`, or in all of a bounded `I`
  when `D` is bounded;
* continuity along a set accumulating at `t₀` from the right upgrades to right continuity at
  `t₀` in the whole domain; hence a set on which `D` is continuous cannot accumulate from the
  right at a right jump.

The right jump condition of size `c` at `t` is written explicitly: for every `δ > 0`, some
`s ∈ I` with `t < s < t + δ` has `D t + c ≤ D s`. Local boundedness alone does not give global
finiteness on a bounded domain (the function `⌈1 / (1 - t)⌉` on `[0, 1)` has a unit right jump
at every `1 - 1 / n`), which is why the global version assumes `D` bounded.
-/
open Set Filter
open scoped Topology

namespace Real

/-- Square-root growth is dominated by an affine function with any positive intercept. -/
private lemma sqrt_mul_le_mul_add (H : ℝ) {e x : ℝ} (he : 0 < e) (hx : 0 ≤ x) :
    √(H * x) ≤ max H 0 / (4 * e) * x + e := by
  have h1 : √(H * x) ≤ √(max H 0 * x) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
  refine h1.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  have hae : 4 * e * (max H 0 / (4 * e) * x) = max H 0 * x := by
    field_simp
  nlinarith [sq_nonneg (max H 0 / (4 * e) * x - e)]

/-- Chaining right jumps of size `c` of an `e`-almost monotone function. -/
private lemma add_card_mul_le_of_almost_monotone {I : Set ℝ} (L : I → ℝ) {c e : ℝ}
    (hmono : ∀ s t : I, s ≤ t → L s ≤ L t + e) {J : Set I}
    (hJ : ∀ t ∈ J, ∀ b : I, t < b → ∃ s : I, t < s ∧ s < b ∧ L t + c ≤ L s)
    (F : Finset I) (hFJ : (F : Set I) ⊆ J) :
    ∀ (m : ℝ) (b : I), m ≤ L b → (∀ t ∈ F, t < b ∧ m ≤ L t) →
      m + F.card * (c - e) ≤ L b := by
  classical
  induction F using Finset.induction_on_max with
  | empty =>
    intro m b hmb _
    simpa using hmb
  | insert a F ha ih =>
    intro m b hmb hF
    have haF : a ∉ F := fun h => lt_irrefl a (ha a h)
    have hFJ' : (F : Set I) ⊆ J := fun x hx => hFJ (Finset.mem_insert_of_mem hx)
    obtain ⟨hab, hma⟩ := hF a (Finset.mem_insert_self a F)
    have h1 := ih hFJ' m a hma fun t ht => ⟨ha t ht, (hF t (Finset.mem_insert_of_mem ht)).2⟩
    obtain ⟨s, -, hsb, hjump⟩ := hJ a (hFJ (Finset.mem_insert_self a F)) b hab
    have h2 := hmono s b hsb.le
    rw [Finset.card_insert_of_notMem haF]
    push_cast
    linarith

/-- The square-root modulus becomes `c / 2`-almost monotonicity after adding a linear term,
and a right jump of size `c` survives adding that nondecreasing term. -/
private lemma almost_monotone_of_sqrt_modulus {I : Set ℝ} (D : I → ℝ) {H : ℝ}
    (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + √(H * ((t : ℝ) - s))) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℝ, 0 ≤ k ∧ (∀ s t : I, s ≤ t → D s + k * s ≤ D t + k * t + c / 2) ∧
      ∀ t : I, (∀ δ > 0, ∃ s : I, t < s ∧ (s : ℝ) < t + δ ∧ D t + c ≤ D s) →
        ∀ b : I, t < b → ∃ s : I, t < s ∧ s < b ∧ D t + k * t + c ≤ D s + k * s := by
  refine ⟨max H 0 / (4 * (c / 2)), by positivity, ?_, ?_⟩
  · intro s t hst
    have h1 := hmod s t hst
    have h2 := sqrt_mul_le_mul_add H (half_pos hc) (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))
    linarith
  · intro t ht b htb
    obtain ⟨s, hts, hsb, hjump⟩ := ht ((b : ℝ) - t) (sub_pos.mpr htb)
    refine ⟨s, hts, show (s : ℝ) < b by linarith, ?_⟩
    have := mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ s from hts.le)
      (show 0 ≤ max H 0 / (4 * (c / 2)) by positivity)
    linarith

/-- Between two points of an arbitrary real domain, a function with a one-sided square-root
modulus has only finitely many right jumps of size at least `c > 0`. No boundedness hypothesis
is needed: the modulus itself bounds the function between the two points. -/
theorem finite_rightJump_Ico_of_sqrt_modulus {I : Set ℝ} (D : I → ℝ) {H : ℝ}
    (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + √(H * ((t : ℝ) - s)))
    {c : ℝ} (hc : 0 < c) (a b : I) :
    {t : I | a ≤ t ∧ t < b ∧
      ∀ δ > 0, ∃ s : I, t < s ∧ (s : ℝ) < t + δ ∧ D t + c ≤ D s}.Finite := by
  obtain ⟨k, -, hmono, hjump⟩ := almost_monotone_of_sqrt_modulus D hmod hc
  set S := {t : I | a ≤ t ∧ t < b ∧
    ∀ δ > 0, ∃ s : I, t < s ∧ (s : ℝ) < t + δ ∧ D t + c ≤ D s}
  by_contra hinf
  have hS : S.Infinite := hinf
  obtain ⟨t₀, ht₀⟩ := hS.nonempty
  have hab : a ≤ b := ht₀.1.trans ht₀.2.1.le
  let L : I → ℝ := fun t => D t + k * t
  obtain ⟨n, hn⟩ := exists_nat_gt ((L b - L a + c / 2) / (c / 2))
  obtain ⟨F, hFS, hFn⟩ := hS.exists_subset_card_eq n
  have hchain := add_card_mul_le_of_almost_monotone L hmono
    (J := S) (fun t ht => hjump t ht.2.2) F hFS (L a - c / 2) b
    (by linarith [hmono a b hab])
    (fun t ht => ⟨(hFS ht).2.1, by linarith [hmono a t (hFS ht).1]⟩)
  rw [hFn] at hchain
  have hn' := (div_lt_iff₀ (half_pos hc)).mp hn
  linarith

/-- On a bounded real domain, a bounded function with a one-sided square-root modulus has only
finitely many right jumps of size at least `c > 0`. -/
theorem finite_rightJump_of_sqrt_modulus {I : Set ℝ} (D : I → ℝ) {H : ℝ}
    (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + √(H * ((t : ℝ) - s)))
    (hI : Bornology.IsBounded I) (hD : Bornology.IsBounded (range D))
    {c : ℝ} (hc : 0 < c) :
    {t : I | ∀ δ > 0, ∃ s : I, t < s ∧ (s : ℝ) < t + δ ∧ D t + c ≤ D s}.Finite := by
  obtain ⟨k, hk, hmono, hjump⟩ := almost_monotone_of_sqrt_modulus D hmod hc
  obtain ⟨R, hR⟩ := hI.subset_closedBall 0
  obtain ⟨B, hB⟩ := hD.subset_closedBall 0
  let L : I → ℝ := fun t => D t + k * t
  have hL (t : I) : |L t| ≤ B + k * R := by
    have h1 : |D t| ≤ B := by
      simpa [Real.dist_eq] using hB (mem_range_self t)
    have h2 : |(t : ℝ)| ≤ R := by
      simpa [Real.dist_eq] using hR t.2
    have h3 : |k * t| ≤ k * R := by
      rw [abs_mul, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left h2 hk
    exact (abs_add_le _ _).trans (add_le_add h1 h3)
  set S := {t : I | ∀ δ > 0, ∃ s : I, t < s ∧ (s : ℝ) < t + δ ∧ D t + c ≤ D s}
  by_contra hinf
  have hS : S.Infinite := hinf
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (B + k * R) / (c / 2))
  obtain ⟨F, hFS, hFn⟩ := hS.exists_subset_card_eq (n + 1)
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s, hts, -, -⟩ := hFS (F.max'_mem hne) 1 one_pos
  have hchain := add_card_mul_le_of_almost_monotone L hmono
    (J := S) (fun t ht => hjump t ht) F hFS (-(B + k * R)) s
    (by linarith [(abs_le.mp (hL s)).1])
    (fun t ht => ⟨(F.le_max' t ht).trans_lt hts, by linarith [(abs_le.mp (hL t)).1]⟩)
  rw [hFn] at hchain
  have hn' := (div_lt_iff₀ (half_pos hc)).mp hn
  have hs := (abs_le.mp (hL s)).2
  push_cast at hchain
  nlinarith

end Real

/-- In a compact subset of an arbitrary real domain, a function with a one-sided square-root
modulus has only finitely many right jumps of size at least `c > 0`. -/
theorem IsCompact.finite_rightJump_of_sqrt_modulus {I : Set ℝ} {K : Set I} (hK : IsCompact K)
    (D : I → ℝ) {H : ℝ} (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + √(H * ((t : ℝ) - s)))
    {c : ℝ} (hc : 0 < c) :
    {t : I | t ∈ K ∧
      ∀ δ > 0, ∃ s : I, t < s ∧ (s : ℝ) < t + δ ∧ D t + c ≤ D s}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, haK, ha⟩ := hK.exists_isLeast hne
  obtain ⟨b, hbK, hb⟩ := hK.exists_isGreatest hne
  apply ((Real.finite_rightJump_Ico_of_sqrt_modulus D hmod hc a b).union
    (finite_singleton b)).subset
  rintro t ⟨htK, ht⟩
  rcases (hb htK).lt_or_eq with htb | rfl
  · exact Or.inl ⟨ha htK, htb, ht⟩
  · exact Or.inr rfl

/-- Under a one-sided modulus, continuity along a set accumulating at `t₀` from the right
bounds the function from above on a whole right neighbourhood of `t₀` in the domain. -/
theorem ContinuousWithinAt.exists_right_lt_add_of_order_modulus {I : Set ℝ} {K : Set I}
    {D : I → ℝ} {t₀ : I} (hD : ContinuousWithinAt D K t₀) {ω : ℝ → ℝ}
    (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + ω ((t : ℝ) - s))
    (hacc : ∀ δ > 0, ∃ u ∈ K, t₀ < u ∧ (u : ℝ) < t₀ + δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : I, t₀ < s → (s : ℝ) < t₀ + δ → D s < D t₀ + ε := by
  obtain ⟨ρ₁, hρ₁, hc⟩ := Metric.continuousWithinAt_iff.mp hD (ε / 2) (half_pos hε)
  obtain ⟨ρ₂, hρ₂, hsmall⟩ := Metric.continuousAt_iff.mp hω (ε / 2) (half_pos hε)
  obtain ⟨u, huK, htu, hu⟩ := hacc (min ρ₁ ρ₂) (lt_min hρ₁ hρ₂)
  have htu' : (t₀ : ℝ) < u := htu
  refine ⟨(u : ℝ) - t₀, sub_pos.mpr htu', fun s hts hs => ?_⟩
  have hts' : (t₀ : ℝ) < s := hts
  have hsu : (s : ℝ) < u := by linarith
  have h1 := hmod s u hsu.le
  have h2 : dist (D u) (D t₀) < ε / 2 := hc huK (by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr htu')]
    linarith [min_le_left ρ₁ ρ₂])
  have h3 : dist (ω ((u : ℝ) - s)) (ω 0) < ε / 2 := hsmall (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hsu)]
    linarith [min_le_right ρ₁ ρ₂])
  rw [Real.dist_eq, hω0, sub_zero] at h3
  rw [Real.dist_eq] at h2
  linarith [(abs_lt.mp h2).2, (abs_lt.mp h3).2]

/-- Under a one-sided modulus, continuity along a set accumulating at `t₀` from the right
upgrades to right continuity at `t₀` in the whole domain. -/
theorem ContinuousWithinAt.continuousWithinAt_Ici_of_order_modulus {I : Set ℝ} {K : Set I}
    {D : I → ℝ} {t₀ : I} (hD : ContinuousWithinAt D K t₀) {ω : ℝ → ℝ}
    (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + ω ((t : ℝ) - s))
    (hacc : ∀ δ > 0, ∃ u ∈ K, t₀ < u ∧ (u : ℝ) < t₀ + δ) :
    ContinuousWithinAt D (Ici t₀) t₀ := by
  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, hup⟩ := hD.exists_right_lt_add_of_order_modulus hω hω0 hmod hacc hε
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.continuousAt_iff.mp hω ε hε
  refine ⟨min δ₁ ρ, lt_min hδ₁ hρ, fun s hs hdist => ?_⟩
  rcases (show t₀ ≤ s from hs).lt_or_eq with hts | rfl
  · have hts' : (t₀ : ℝ) < s := hts
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hts')] at hdist
    have h1 := hup s hts (by linarith [min_le_left δ₁ ρ])
    have h2 := hmod t₀ s hts.le
    have h3 : dist (ω ((s : ℝ) - t₀)) (ω 0) < ε := hsmall (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hts')]
      linarith [min_le_right δ₁ ρ])
    rw [Real.dist_eq, hω0, sub_zero] at h3
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(abs_lt.mp h3).2]
  · simpa using hε

/-- A set on which `D` is continuous at `t₀` cannot accumulate at `t₀` from the right when `D`
has a right jump of positive size at `t₀` and satisfies a one-sided modulus. -/
theorem ContinuousWithinAt.exists_right_gap_of_rightJump {I : Set ℝ} {K : Set I}
    {D : I → ℝ} {t₀ : I} (hD : ContinuousWithinAt D K t₀) {ω : ℝ → ℝ}
    (hω : ContinuousAt ω 0) (hω0 : ω 0 = 0)
    (hmod : ∀ s t : I, s ≤ t → D s ≤ D t + ω ((t : ℝ) - s)) {c : ℝ} (hc : 0 < c)
    (hjump : ∀ δ > 0, ∃ s : I, t₀ < s ∧ (s : ℝ) < t₀ + δ ∧ D t₀ + c ≤ D s) :
    ∃ δ > 0, ∀ u ∈ K, ¬ (t₀ < u ∧ (u : ℝ) < t₀ + δ) := by
  by_contra h
  push Not at h
  obtain ⟨δ, hδ, hup⟩ := hD.exists_right_lt_add_of_order_modulus hω hω0 hmod
    (fun δ hδ => by simpa only [and_assoc] using h δ hδ) hc
  obtain ⟨s, hts, hs, hjs⟩ := hjump δ hδ
  linarith [hup s hts hs]
