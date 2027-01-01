/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarSpatialDifferential
import RicciFlow.VolumeDichotomy.SpatialDiffeomorphFactorNoncollapse

/-! Contracting actual ambient curvature derivatives before restriction to a
specified smooth line-product factor gives its genuine scalar differential
bound. All scalar identities follow from the actual product metric. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : CompleteSpace F := FiniteDimensional.complete ℝ F

omit [SigmaCompactSpace M] in
/-- Restrict the actual scalar estimate to a factor in the flat-model convention. -/
theorem SpatialScalarDifferentialBound.factor_of_product_flat_real
    (g : SmoothRiemannianMetric I M) {η : ℝ}
    (hg : SpatialScalarDifferentialBound (g.prod (flatModelMetric ℝ)) η) :
    SpatialScalarDifferentialBound g η := by
  have hflat : flatModelMetric ℝ = euclideanMetric (E := ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  rw [hflat] at hg
  exact SpatialScalarDifferentialBound.factor_of_product_real g hg

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- Scalar curvature in the specified actual product is the factor scalar. -/
theorem scalar_eq_factor_of_diffeomorph_product_flat_real
    (G : SmoothRiemannianMetric J N) (g : SmoothRiemannianMetric I M)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), J⟯ N)
    (hmetric : Diffeomorph.pullbackMetricCross G Φ = g.prod (flatModelMetric ℝ))
    (x : M) (r : ℝ) : metricScalarAt G (Φ (x,r)) = metricScalarAt g x := by
  have hΦ := metricScalar_cross G Φ (x,r)
  rw [hmetric] at hΦ
  have hp : metricScalarAt (g.prod (flatModelMetric ℝ)) (x,r) = metricScalarAt g x := by
    rw [metricScalarAt_productMetric,
      metricScalarAt_eq_zero_of_finrank_le_one (flatModelMetric ℝ) (by simp),add_zero]
  exact hΦ.symm.trans hp

omit [SigmaCompactSpace M] in
/-- A genuine ambient curvature derivative estimate produces the factor's
scalar differential estimate, with no factor curvature-jet assumption. -/
theorem spatialScalarDifferentialBound_of_ambient_product_curvature
    (G : SmoothRiemannianMetric J N) (g : SmoothRiemannianMetric I M)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), J⟯ N)
    (hmetric : Diffeomorph.pullbackMetricCross G Φ = g.prod (flatModelMetric ℝ))
    (hpos : ∀ x, 0 < metricScalarAt g x) (C : ℝ)
    (hRm : ∀ x, curvDerivNorm 1 G x ≤ C * (metricScalarAt G x) ^ ((3 : ℝ) / 2)) :
    SpatialScalarDifferentialBound g (max 2 ((Module.finrank ℝ F : ℝ)^3*C)) := by
  have hposG : ∀ y, 0 < metricScalarAt G y := by
    intro y
    let z := Φ.symm y
    have he : Φ (z.1,z.2) = y := Φ.apply_symm_apply y
    have hs := scalar_eq_factor_of_diffeomorph_product_flat_real G g Φ hmetric z.1 z.2
    rw [he] at hs
    rw [hs]
    exact hpos z.1
  have hb := spatialScalarDifferentialBound_of_curvDerivNorm G C hposG hRm
  have hp := SpatialScalarDifferentialBound.pullbackMetricCross G Φ hb
  rw [hmetric] at hp
  exact SpatialScalarDifferentialBound.factor_of_product_flat_real g hp

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- An actual uniform factor scalar bound bounds the ambient product slice. -/
theorem scalar_bounded_of_diffeomorph_product_flat_real
    (G : SmoothRiemannianMetric J N) (g : SmoothRiemannianMetric I M)
    (Φ : (M × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), J⟯ N)
    (hmetric : Diffeomorph.pullbackMetricCross G Φ = g.prod (flatModelMetric ℝ))
    (B : ℝ) (hB : ∀ x, metricScalarAt g x ≤ B) : ∀ y, metricScalarAt G y ≤ B := by
  intro y
  let z := Φ.symm y
  have he : Φ (z.1,z.2) = y := Φ.apply_symm_apply y
  have hs := scalar_eq_factor_of_diffeomorph_product_flat_real G g Φ hmetric z.1 z.2
  rw [he] at hs
  exact hs.trans_le (hB z.1)

end RicciFlow.VolumeDichotomy
