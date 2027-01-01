/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.ModelCurvatureLimit

/-! Exact model annulus masses, with ordered nonnegative endpoints. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Set MeasureTheory
open scoped ENNReal

/-- The nonnegative model density integral equals the difference of
radial model volumes, including a zero-width annulus. -/
theorem lintegral_hyperbolicDensity_Ioc (d : ℕ) {q a b : ℝ}
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal (hyperbolicDensity q d t)) =
      ENNReal.ofReal (hyperbolicRadialVolume q d b - hyperbolicRadialVolume q d a) := by
  have hf := (hyperbolicDen_continuous q d).intervalIntegrable (μ := volume) a b
  rw [← ofReal_integral_eq_lintegral_ofReal hf.1]
  · congr 1
    rw [← intervalIntegral.integral_of_le hab]
    have hh := intervalIntegral.integral_add_adjacent_intervals
      ((hyperbolicDen_continuous q d).intervalIntegrable (μ := volume) 0 a) hf
    exact (eq_sub_iff_add_eq.mpr (by simpa only [hyperbolicRadialVolume, add_comm] using hh))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hyperbolicDensity_pos hq (ha.trans_lt ht.1)).le
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
