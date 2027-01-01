/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.ShortGeodesicKernel

/-! # Distance support of every actual short-geodesic kernel -/
set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every nonzero kernel contribution has the stated distance bound, independently
of local invertibility or derivative estimates. -/
theorem shortGeodesicKernel_support_distance
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) {r : ℝ} (hr : 0 < r)
    (p y : M) (hy : shortGeodesicKernel g hg r p y ≠ 0) :
    riemannianEDist I p y ≤ ENNReal.ofReal (r / 2) := by
  let F := intrinsicFramedExp (I := I) g hg p
  let w := shortGeodesicWeight (E := E) r
  have hex : ∃ z : F ⁻¹' {y}, w z ≠ 0 := by
    by_contra h
    apply hy
    simp only [not_exists, not_not] at h
    change (∑' z : F ⁻¹' {y}, w z) = 0
    simp only [h, tsum_zero]
  obtain ⟨z, hz⟩ := hex
  have hmem : y ∈ F '' Metric.closedBall (0 : E) (r / 2) :=
    ⟨z, (shortGeodesicWeight_properties (E := E) hr).2.1 (subset_closure hz), z.property⟩
  rw [intrinsicFramedExp_image_closedBall g hg p (by positivity)] at hmem
  exact hmem

end RicciFlow.Geometry.Exponential
