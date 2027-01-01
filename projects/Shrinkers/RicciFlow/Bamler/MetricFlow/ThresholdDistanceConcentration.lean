/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ThresholdDistance
import RicciFlow.Bamler.MetricFlow.SupportApproximation

/-! # Finiteness of threshold-one distance under concentration -/

set_option autoImplicit false
open Set MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal
universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- On a single slice the threshold distance is bounded by its original
spatial distance, using the actual equal-time Dirac kernels. -/
theorem thresholdEDist_same_time_le (F : MetricFlow.{u} I) (floor : WithBot ℝ)
    (t : I) (ht : floor ≤ ((t : ℝ) : WithBot ℝ)) (x y : F.Slice t) :
    F.thresholdEDist floor ⟨t, x⟩ ⟨t, y⟩ ≤ edist x y := by
  have h := F.thresholdEDist_le_cost floor ⟨t, x⟩ ⟨t, y⟩ t ht le_rfl le_rfl
  simpa [thresholdCost, F.kernelProbability_self, wassersteinOnePrimal_eq_wassersteinOne,
    wassersteinOne_dirac_dirac] using h

/-- Concentration guarantees finite threshold distance between all points at
or above the comparison floor, including distinct time slices. -/
theorem thresholdEDist_lt_top (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (floor : WithBot ℝ) (x y : F.SpaceTime)
    (hx : floor ≤ ((x.time : ℝ) : WithBot ℝ))
    (hy : floor ≤ ((y.time : ℝ) : WithBot ℝ)) : F.thresholdEDist floor x y < ⊤ := by
  have h (x y : F.SpaceTime) (hx : floor ≤ ((x.time : ℝ) : WithBot ℝ))
      (hxy : x.time ≤ y.time) : F.thresholdEDist floor x y < ⊤ := by
    apply lt_of_le_of_lt (F.thresholdEDist_le_cost floor x y x.time hx le_rfl hxy)
    change max _ _ < ⊤
    rw [F.kernelProbability_self, wassersteinOnePrimal_comm]
    exact max_lt ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr
      (F.wassersteinOnePrimal_kernel_dirac_ne_top hF x.time y.time hxy y.point x.point))
  rcases le_total x.time y.time with hxy | hyx
  · exact h x y hx hxy
  · rw [F.thresholdEDist_comm]
    exact h y x hy hyx

end Bamler.MetricFlow
