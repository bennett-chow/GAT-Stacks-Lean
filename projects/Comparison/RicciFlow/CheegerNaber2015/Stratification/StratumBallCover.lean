/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.AxisTubeCover

/-! Open-ball covers with controlled cardinality and centers belonging to the covered set. -/

noncomputable section

open Set

namespace Metric

/-- A set is covered by at most C open balls of radius s, centered in the set itself. -/
def HasCenteredBallCover {M : Type*} [MetricSpace M] (U : Set M) (s C : ℝ) : Prop :=
  ∃ T : Finset M, (T : Set M) ⊆ U ∧ (T.card : ℝ) ≤ C ∧ ∀ y ∈ U, ∃ x ∈ T, dist y x < s

theorem HasCenteredBallCover.mono_bound {M : Type*} [MetricSpace M] {U : Set M} {s C D : ℝ}
    (h : HasCenteredBallCover U s C) (hCD : C ≤ D) : HasCenteredBallCover U s D := by
  obtain ⟨t, ht, hcard, hcov⟩ := h
  exact ⟨t, ht, hcard.trans hCD, hcov⟩

/-- Near an approximating j-axis, a radius-r subset costs at most (24/γ)^j balls at mesh γr. -/
theorem hasCenteredBallCover_of_axis_concentration {M Z : Type*} [MetricSpace M] [MetricSpace Z]
    {p : M} {j : ℕ} {R r e γ : ℝ} (hR : 0 ≤ R) (hr : 0 < r) (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (F : closedBall (SplitCone.vertex : SplitCone j Z) R → closedBall p R)
    (hf : IsBasedBallApproximation hR F e) (he : e ≤ γ * r / 8) {U : Set M}
    (hU : U ⊆ closedBall p r) (haxis : ∀ y ∈ U, ∃ a,
      ∃ ha : SplitCone.axis a ∈ closedBall (SplitCone.vertex : SplitCone j Z) R,
      dist y (F ⟨SplitCone.axis a, ha⟩).val ≤ γ * r / 8) :
    HasCenteredBallCover U (γ * r) ((24 / γ) ^ j) := by
  let s := γ * r / 8
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨t, ht, hcard, hcov⟩ := exists_finset_cover_of_axis_tube hr.le hR hs.le hs F hf U hU haxis
  have hsr : γ * r ≤ r := mul_le_of_le_one_left hr.le hγ₁
  have hdiv : (2 * (r + s + 2 * e) + s) / s ≤ 24 / γ := by
    rw [div_le_div_iff₀ hs hγ]
    have ha : 2 * (r + s + 2 * e) + s ≤ 3 * r := by dsimp [s]; linarith
    calc
      _ ≤ (3 * r) * γ := mul_le_mul_of_nonneg_right ha hγ.le
      _ = 24 * s := by dsimp [s]; ring
  refine ⟨t, ht, hcard.trans (pow_le_pow_left₀ (by
    have he₀ := dist_nonneg.trans hf.center
    positivity) hdiv _), fun y hy => ?_⟩
  obtain ⟨x, hx, hd⟩ := hcov y hy
  exact ⟨x, hx, hd.trans_lt (by dsimp [s]; linarith [mul_pos hγ hr])⟩

end Metric
