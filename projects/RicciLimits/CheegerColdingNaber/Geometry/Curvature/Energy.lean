/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Curvature.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-!
# Four-dimensional curvature energy under metric scaling

These statements use the actual metric curvature tensor, its induced squared norm
and the Riemannian volume measure constructed in the pinned geometry dependency.
The lower-integral identity includes infinite energy and arbitrary integration
sets. It is the scaling step, not the local curvature estimate, in CN's global
energy-to-ALE argument (published Corollary 8.85, arXiv Corollary 8.86).
-/

open MeasureTheory DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local instance : MeasurableSpace M := borel M

/-- In dimension four, Riemannian volume scales by the square of the metric factor. -/
theorem volume_scaleMetric_dim_four (hdim : Module.finrank ℝ E = 4)
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure I M (scaleMetric c hc g) =
      ENNReal.ofReal (c ^ 2) • riemannianVolumeMeasure I M g := by
  rw [volume_scaleMetric, hdim, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  congr 2
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc.le]

variable [CompleteSpace E]

/-- Four-dimensional `L²` curvature energy is invariant under positive metric scaling. -/
theorem lintegral_metricRm_normSq_scale_dim_four (hdim : Module.finrank ℝ E = 4)
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (s : Set M) :
    (∫⁻ x in s, ENNReal.ofReal
      (normSq0S (scaleMetric c hc g) x 4 (metricRm04 (scaleMetric c hc g) x))
      ∂riemannianVolumeMeasure I M (scaleMetric c hc g)) =
    ∫⁻ x in s, ENNReal.ofReal (normSq0S g x 4 (metricRm04 g x))
      ∂riemannianVolumeMeasure I M g := by
  rw [volume_scaleMetric_dim_four hdim, Measure.restrict_smul, lintegral_smul_measure]
  simp_rw [metricRm_normSq_scale, ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hcancel : c ^ 2 * (c⁻¹) ^ 2 = 1 := by field_simp
  rw [hcancel, ENNReal.ofReal_one, one_mul]

end DifferentialGeometry.Integral.Measure
