/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.Statements
import RicciFlow.Geometry.Curvature.Metric.NormScaling
import RicciFlow.Geometry.Comparison.Isoperimetry.Scaling

/-!
# Scaling transport for the actual pseudolocality inputs

These laws concern the original geometric quantities; none is a proof of an
endpoint or a shared kernel producer.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- One global curvature bound remains one global bound after positive scaling. -/
theorem UniformCurvatureBound.parabolic {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : UniformCurvatureBound g J) (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    UniformCurvatureBound (fun s => scaleMetric c hc (g (t₀ + s / c)))
      ((fun s => t₀ + s / c) ⁻¹' J) := by
  obtain ⟨C, hC, hbound⟩ := hg
  refine ⟨c⁻¹ * C, mul_nonneg (inv_nonneg.mpr hc.le) hC, ?_⟩
  intro s hs x
  change Real.sqrt _ ≤ _
  rw [RicciFlow.Geometry.Curvature.rmNorm_scaleMetric]
  exact mul_le_mul_of_nonneg_left (hbound _ hs x) (inv_nonneg.mpr hc.le)

/-- Initial scalar and source C1 isoperimetric hypotheses scale on the same actual
ball, with radius multiplied by the square root of the metric factor. -/
theorem InitialGeometry.scaleMetric [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {p : M} {r δ : ℝ}
    (h : InitialGeometry g p r δ) (hr : 0 < r) (c : ℝ) (hc : 0 < c) :
    InitialGeometry (scaleMetric c hc g) p (Real.sqrt c * r) δ := by
  have hball := riemannianBallOf_scaleMetric c hc g p r
  constructor
  · intro x hx
    rw [hball] at hx
    rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric]
    have hb := mul_le_mul_of_nonneg_left (h.1 x hx) (inv_nonneg.mpr hc.le)
    have heq : -(1 / (Real.sqrt c * r) ^ 2) = c⁻¹ * (-(1 / r ^ 2)) := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      field_simp
    rwa [heq]
  · rw [hball]
    exact (RicciFlow.Geometry.Comparison.Isoperimetry.almostEuclideanOn_scaleMetric_iff
      g c hc δ _).mpr h.2

end RicciFlow.Pseudolocality
