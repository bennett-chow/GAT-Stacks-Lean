/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Cancellation of metric-volume and density scaling in real integrals -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.Measure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The inverse dimensional density factor cancels the volume change
under positive constant metric scaling. Compactness, regularity of the
integrand and an integrability premise are unnecessary. -/
theorem integral_scaleMetric_density (g : SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c) (f : M → ℝ) :
    (∫ x, c ^ (-(Module.finrank ℝ E : ℝ) / 2) * f x
      ∂riemannianVolumeMeasure I M (scaleMetric c hc g)) =
      ∫ x, f x ∂riemannianVolumeMeasure I M g := by
  let n := Module.finrank ℝ E
  have hsqrt : (Real.sqrt c) ^ n = c ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    ring
  have hcancel : (Real.sqrt c) ^ n * c ^ (-(n : ℝ) / 2) = 1 := by
    rw [hsqrt, ← Real.rpow_add hc]
    rw [show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [volume_scaleMetric c hc g, integral_smul_measure, integral_const_mul,
    smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg c),
    ← mul_assoc, hcancel, one_mul]

end DifferentialGeometry.Integral.Measure
