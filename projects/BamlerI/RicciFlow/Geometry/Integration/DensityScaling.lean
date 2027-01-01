/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exact integral invariance for a density with inverse volume scaling -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Integration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The inverse dimensional density factor cancels the actual Riemannian
volume factor on the same set. This is a measure identity, not a producer of
a heat-kernel or Harnack-density scaling law. -/
theorem setIntegral_inverse_volume_scaled_density
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) (v : M → ℝ) (A : Set M) :
    (∫ x in A, c ^ (-(Module.finrank ℝ E : ℝ) / 2) * v x
      ∂riemannianVolumeMeasure (I := I) (M := M) (scaleMetric c hc g)) =
      ∫ x in A, v x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  rw [volume_scaleMetric, Measure.restrict_smul, integral_smul_measure,
    integral_const_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg c),
    smul_eq_mul]
  have heq : c ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      (Real.sqrt c ^ Module.finrank ℝ E)⁻¹ := by
    rw [neg_div, Real.rpow_neg hc.le, Real.rpow_div_two_eq_sqrt _ hc.le, Real.rpow_natCast]
  rw [heq, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Real.sqrt_pos.mpr hc).ne'), one_mul]

/-- The same signed density integral is invariant on the correspondingly
scaled actual open Riemannian ball. -/
theorem ballIntegral_inverse_volume_scaled_density
    (g : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (v : M → ℝ) (p : M) (r : ℝ) :
    (∫ x in riemannianBallOf (scaleMetric c hc g) p (Real.sqrt c * r),
      c ^ (-(Module.finrank ℝ E : ℝ) / 2) * v x
      ∂riemannianVolumeMeasure (I := I) (M := M) (scaleMetric c hc g)) =
      ∫ x in riemannianBallOf g p r, v x
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  rw [riemannianBallOf_scaleMetric]
  exact setIntegral_inverse_volume_scaled_density g hc v _

end RicciFlow.Geometry.Integration
