/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.QuaternionArea
import DifferentialGeometry.Geometry.Metric.Construction.Immersion
import DifferentialGeometry.Geometry.Metric.Pullback.Euclidean
import DifferentialGeometry.Topology.Embedding.Sphere

/-! # Intrinsic area of induced collar spheres in dimension four -/

noncomputable section
open MeasureTheory Set Manifold Metric
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry PDE.RicciFlow.Perelman.KappaSolutions
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "S₃" => sphere (0 : V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The metric induced by the actual dilation of the unit three-sphere into the collar. -/
def sphereSliceMetric (G : SmoothRiemannianMetric (𝓡 4) V₄) (r : ℝ) (hr : 0 < r) :
    SmoothRiemannianMetric (𝓡 3) S₃ :=
  let D := (LinearEquiv.smulOfNeZero ℝ V₄ r hr.ne').toContinuousLinearEquiv.toDiffeomorph
  immersionInducedMetric (Diffeomorph.pullbackMetric G D)
    (isSmoothEmbedding_coe_sphere (n := 3) (E := V₄)).isImmersion

theorem sphereSliceMetric_inner (G : SmoothRiemannianMetric (𝓡 4) V₄) (r : ℝ) (hr : 0 < r)
    (u : S₃) (v w : TangentSpace (𝓡 3) u) :
    (sphereSliceMetric G r hr).inner u v w =
      G.inner (r • u.val) (r • dIncl (n := 3) u v) (r • dIncl (n := 3) u w) := by
  let T := (LinearEquiv.smulOfNeZero ℝ V₄ r hr.ne').toContinuousLinearEquiv
  have hD (z : V₄) : mfderiv (𝓡 4) (𝓡 4) T.toDiffeomorph z = T.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (T.toContinuousLinearMap : V₄ → V₄) z = _
    exact T.toContinuousLinearMap.fderiv
  rw [sphereSliceMetric,immersionInducedMetric_inner,Diffeomorph.pullbackMetric_inner,hD]
  rfl

/-- A fixed measure domination for arbitrary positive collar radii at most two. -/
theorem sphereSliceMetric_area_le (G : SmoothRiemannianMetric (𝓡 4) V₄) {r : ℝ}
    (hr : 0 < r) (hr₂ : r ≤ 2)
    (hg : ∀ u : S₃, ∀ v : V₄, G.inner (r • u.val) v v ≤ 4 * ‖v‖ ^ 2) :
    borelMetricVolume (sphereSliceMetric G r hr) ≤
      (64 * roundToAngularAreaRatio) • (volume : Measure V₄).toSphere := by
  have h := borelMetricVolume_le (roundMetric (n := 3) (E := V₄)) (sphereSliceMetric G r hr)
    (Q := 16) (by norm_num) (fun u v => by
      rw [sphereSliceMetric_inner,roundMetric_inner,real_inner_self_eq_norm_sq]
      have h' := hg u (r • dIncl (n := 3) u v)
      rw [norm_smul,Real.norm_of_nonneg hr.le,mul_pow] at h'
      nlinarith [mul_le_mul_of_nonneg_right (show r ^ 2 ≤ 4 by nlinarith) (sq_nonneg ‖dIncl u v‖)])
  rw [finrank_euclideanSpace_fin,roundArea_eq_smul_angular,smul_smul] at h
  norm_num at h
  exact h

end DifferentialGeometry.FourManifold
