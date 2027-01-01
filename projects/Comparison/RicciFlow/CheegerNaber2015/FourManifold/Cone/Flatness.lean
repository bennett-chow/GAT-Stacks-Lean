/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Cone.Nullity
import DifferentialGeometry.Geometry.Metric.ConeChart.Coordinates

/-! # Exact flatness of the smooth part of a four-dimensional Ricci-flat metric cone -/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature Geometry.Connection Geometry.Riemannian
attribute [local instance] ConeChart.topology ConeChart.charted ConeChart.smooth ConeChart.t2
  ConeChart.sigmaCompact
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Every four-dimensional smooth cone chart in a Ricci-flat region is exactly flat.
The link dimension is implicit in the actual chart, and no information about its curvature
or topology is assumed. -/
theorem riemannOp_eq_zero_of_ricciFlat_coneChart (g : SmoothRiemannianMetric I M)
    {U : Set M} {m : ℕ} (C : ConeChart m g U) (hd : Module.finrank ℝ E = 4)
    (hRic : ∀ x ∈ U, ∀ v w, ricciTensor g x v w = 0) {p : M} (hp : p ∈ U) :
    riemannOp (LeviCivita g) p = 0 := by
  have hp' : p ∈ C.map.target := C.target_eq.symm ▸ hp
  let z := C.map.symm p
  have hz : z ∈ C.map.source := C.map.map_target hp'
  have heq : C.map z = p := C.map.right_inv hp'
  rw [← heq]
  let e := mfderiv (𝓘(ℝ,ℝ).prod (𝓡 m)) I C.map z (1,0)
  apply riemannOp_eq_zero_of_four_dimensional_nullity g (C.map z) hd e
  · have h := C.radial_metric z hz (1,0) (1,0)
    have hz₀ : C.metric.inner z.2 0 0 = 0 := (C.metric.inner z.2 0).map_zero
    change g.inner (C.map z) e e = (1 : ℝ) * 1 + z.1 ^ 2 * C.metric.inner z.2 0 0 at h
    simpa only [hz₀, one_mul, mul_zero, add_zero] using h
  · exact C.radial_curvature_zero hz
  · exact hRic _ (heq.symm ▸ hp)

end DifferentialGeometry.FourManifold
