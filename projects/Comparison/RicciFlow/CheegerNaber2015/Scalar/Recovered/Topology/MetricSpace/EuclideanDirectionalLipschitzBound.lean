/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Sharp Euclidean Lipschitz control from all unit scalar directions. -/
noncomputable section
open Set
open scoped BigOperators NNReal

/-- Unit scalar-direction bounds give the sharp Euclidean bound on the
coordinate map, without a dimension-dependent loss. -/
theorem lipschitzOnWith_euclidean_of_unit_combinations_bound
    {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι] {S : Set Z} (F : ι → Z → ℝ) {K : ℝ≥0}
    (hF : ∀ c : ι → ℝ, (∑ j, c j ^ 2) = 1 →
      LipschitzOnWith K (fun x => ∑ j, c j * F j x) S) :
    LipschitzOnWith K (fun x => WithLp.toLp 2 (fun j => F j x)) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j => F j x - F j y)
  simp only [dist_eq_norm]
  change ‖v‖ ≤ K * dist x y
  by_cases hv : v = 0
  · rw [hv, norm_zero]
    exact mul_nonneg K.coe_nonneg dist_nonneg
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let c (j : ι) := v j / ‖v‖
  have hc : ∑ j, c j ^ 2 = 1 := by
    simp only [c, div_pow, ← Finset.sum_div]
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact div_self (pow_ne_zero _ hn)
  have heq : (∑ j, c j * F j x) - ∑ j, c j * F j y = ‖v‖ := by
    calc
      _ = ∑ j, (v j / ‖v‖) * v j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        change (v j / ‖v‖) * F j x - (v j / ‖v‖) * F j y =
          (v j / ‖v‖) * (F j x - F j y)
        ring
      _ = (∑ j, (v j) ^ 2) / ‖v‖ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ‖v‖ := by
        rw [← EuclideanSpace.real_norm_sq_eq]
        field_simp
  have hh := (hF c hc).dist_le_mul x hx y hy
  simpa only [Real.dist_eq, heq, abs_of_nonneg (norm_nonneg v)] using hh
