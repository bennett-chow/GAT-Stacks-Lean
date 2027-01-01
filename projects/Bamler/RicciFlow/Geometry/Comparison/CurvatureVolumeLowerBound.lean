/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.CurvatureVolumeConstant

/-! # The dimensional local curvature-volume injectivity theorem -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry.Comparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The positive constant is the previously defined function of dimension
and volume only. The actual full-curvature norm is bounded only on B(p,1).
No global curvature or global Ricci hypothesis is required. -/
theorem intrinsicInjectivityRadiusOf_ge_curvatureVolumeConstant
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g) (p : M)
    {v : ℝ}
    (hRm : ∀ y ∈ riemannianBallOf g p 1,
      Real.sqrt (Tensor0SBundle.normSq0S g y 4 (metricRm04At g y)) ≤ 1)
    (hvol : ENNReal.ofReal v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p 1)) :
    ENNReal.ofReal (curvatureVolumeInjectivityConstant (Module.finrank ℝ E) v) ≤
      intrinsicInjectivityRadiusOf g hc p := by
  rw [ofReal_curvatureVolumeInjectivityConstant
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))]
  have h := injectivity_lower_bound_of_unit_curvature_volume g hc p hRm hvol
  dsimp only at h
  rw [unitSphereMeasure_eq_model E] at h
  exact h

end RicciFlow.Geometry.Comparison
