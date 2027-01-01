/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Isoperimetry.Local
import RicciFlow.Analysis.Integration.Measure.RiemannianHausdorffScaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-!
# Scale invariance of the actual source isoperimetric inequality

The same C1 regular domains are tested. Both volume and boundary area are the
actual metric quantities, and extended values are retained throughout.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison.Isoperimetry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The exact area-volume inequality is invariant under positive metric scaling,
without assuming finite area or finite volume of the test set. -/
theorem isoperimetricInequality_scaleMetric_iff (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (δ : ℝ) (Ω : Set M) :
    IsoperimetricInequality (scaleMetric c hc g) δ Ω ↔ IsoperimetricInequality g δ Ω := by
  let n := Module.finrank ℝ E
  let k := ENNReal.ofReal (Real.sqrt c)
  let V := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g Ω
  let B := boundaryArea g Ω
  let D := ENNReal.ofReal (1 - δ) * euclideanConstant n
  have hk0 : k ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc))
  have hktop : k ≠ ⊤ := ENNReal.ofReal_ne_top
  change D * (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M
    (scaleMetric c hc g) Ω) ^ (n - 1) ≤ boundaryArea (scaleMetric c hc g) Ω ^ n ↔
      D * V ^ (n - 1) ≤ B ^ n
  rw [DifferentialGeometry.Integral.Measure.volume_scale_apply, boundaryArea_scaleMetric]
  change D * (k ^ n * V) ^ (n - 1) ≤ (k ^ (n - 1) * B) ^ n ↔
    D * V ^ (n - 1) ≤ B ^ n
  simp only [mul_pow, ← pow_mul]
  rw [Nat.mul_comm (n - 1) n]
  rw [show D * (k ^ (n * (n - 1)) * V ^ (n - 1)) =
    k ^ (n * (n - 1)) * (D * V ^ (n - 1)) by ac_rfl]
  exact ENNReal.mul_le_mul_iff_right (pow_ne_zero _ hk0) (ENNReal.pow_ne_top hktop)

/-- Source C1 isoperimetry is invariant on the same region and with the same deficit. -/
theorem almostEuclideanOn_scaleMetric_iff (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (δ : ℝ) (U : Set M) :
    AlmostEuclideanOn (scaleMetric c hc g) δ U ↔ AlmostEuclideanOn g δ U := by
  constructor
  · intro h Ω hΩ hconn hregular hsub
    exact (isoperimetricInequality_scaleMetric_iff g c hc δ Ω).mp
      (h Ω hΩ hconn hregular hsub)
  · intro h Ω hΩ hconn hregular hsub
    exact (isoperimetricInequality_scaleMetric_iff g c hc δ Ω).mpr
      (h Ω hΩ hconn hregular hsub)

end RicciFlow.Geometry.Comparison.Isoperimetry
