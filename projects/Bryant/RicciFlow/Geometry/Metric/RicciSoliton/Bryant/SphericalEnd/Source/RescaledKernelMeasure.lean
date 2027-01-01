/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Analysis.Heat.Evolving.KernelScalingGeometry

/-! # Physical conjugate measures under parabolic change of units

The heat density and the Riemannian volume form carry reciprocal factors.
The resulting identity holds for the actual measures, including equal-time
Dirac masses, and does not require a choice of heat-kernel construction.
-/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The parabolically rescaled physical conjugate measure equals the original
measure at the inverse times, for every positive dilation and every pole. -/
theorem conjugateKernelMeasure_rescaled (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (c : ℝ) (hc : 0 < c) (b s t : ℝ) (hst : s ≤ t) (x : M) :
    conjugateKernelMeasure (rescaledMetricFamily g c hc b)
      (rescaledKernel (Module.finrank ℝ E) K c b) t x s =
        conjugateKernelMeasure g K (b + t / c) x (b + s / c) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hlt' := add_lt_add_right (div_lt_div_of_pos_right hlt hc) b
  rw [conjugateKernelMeasure_of_lt _ _ hlt, conjugateKernelMeasure_of_lt _ _ hlt']
  let d := Real.sqrt c ^ Module.finrank ℝ E
  have hd : 0 < d := pow_pos (Real.sqrt_pos.mpr hc) _
  have he : c ^ (-(Module.finrank ℝ E : ℝ) / 2) = d⁻¹ := by
    rw [neg_div, Real.rpow_neg hc.le, Real.rpow_div_two_eq_sqrt _ hc.le, Real.rpow_natCast]
  let f (y : M) := ENNReal.ofReal (K x (b + t / c) y (b + s / c))
  have hf : (fun y => ENNReal.ofReal (rescaledKernel (Module.finrank ℝ E) K c b x t y s)) =
      ENNReal.ofReal d⁻¹ • f := by
    funext y
    simp only [rescaledKernel, he, Pi.smul_apply, smul_eq_mul, f,
      ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
  rw [hf]
  change ((riemannianVolumeMeasure I M (scaleMetric c hc (g (b + s / c)))).withDensity
    (ENNReal.ofReal d⁻¹ • f)) = _
  rw [volume_scaleMetric, withDensity_smul_measure, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    smul_smul, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c), ← ENNReal.ofReal_mul hd.le,
    mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_smul]
  rfl

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
