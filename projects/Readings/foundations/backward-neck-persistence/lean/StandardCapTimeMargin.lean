/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardTerminalBlowup

/-!
# A common time to test all bounded surgery scales

At one fraction of the standard lifetime the scalar curvature of every rescaled
standard metric exceeds the allowed observation bound. The extra term absorbs
one unit of comparison error measured in standard cap units.
-/

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow

namespace RicciFlow.SurgeryCap

/-- For every squared metric scale `a ≤ B` the same standard time works at every point. -/
theorem exists_common_scalar_test_time (B K : ℝ) (hB : 0 < B) (hK : 0 ≤ K) :
    ∃ θ ∈ Ioo (3 / 4 : ℝ) 1, ∀ (S : StandardSolution)
      (z : EuclideanSpace ℝ (Fin 3)) (a : ℝ) (ha : 0 < a), a ≤ B →
        K + a⁻¹ < metricScalarAt (scaleMetric a ha (S.val.metric θ)) z := by
  obtain ⟨c, hc, hscalar⟩ := exists_standard_scalar_lower_bound
  let d := 8 * (c + B * K + 2)
  have hBK : 0 ≤ B * K := mul_nonneg hB.le hK
  have hd : 0 < d := by dsimp [d]; linarith
  have ht : c / d < 1 / 4 := (div_lt_iff₀ hd).mpr (by dsimp [d]; linarith)
  let θ := 1 - c / d
  have hθ : θ ∈ Ioo (3 / 4 : ℝ) 1 := by
    constructor
    · dsimp [θ]; linarith
    · exact sub_lt_self _ (div_pos hc hd)
  refine ⟨θ, hθ, ?_⟩
  intro S z a ha hab
  have htime : θ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  have hden : d = c / (1 - θ) := by
    have hsub : 1 - θ = c / d := by dsimp [θ]; ring
    rw [hsub, div_div_eq_mul_div, mul_comm c, mul_div_cancel_right₀ _ hc.ne']
  have hmodel : d ≤ metricScalarAt (S.val.metric θ) z :=
    hden ▸ hscalar S z θ htime
  have hroom : K * a + 1 < d := by
    have hprod := mul_le_mul_of_nonneg_right hab hK
    dsimp [d]
    linarith [mul_comm K a]
  rw [metricScalarAt_scaleMetric, ← div_eq_inv_mul]
  apply (lt_div_iff₀ ha).mpr
  rw [add_mul, inv_mul_cancel₀ ha.ne', add_comm]
  linarith

end RicciFlow.SurgeryCap
