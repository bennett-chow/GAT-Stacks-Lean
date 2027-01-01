/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.ScalarGradientNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Cross
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Geometry.Metric.Product.ScalarCurvature
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Actual scalar differential estimates obtained by contracting the genuine
first covariant derivative of curvature. The estimate transports through
actual local isometries and restricts to an actual product factor. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [T2Space N]

/-- The actual scalar differential has the geometric S^(3/2) estimate. -/
def SpatialScalarDifferentialBound (g : SmoothRiemannianMetric I M) (η : ℝ) : Prop :=
  ∀ x (v : TangentSpace I x),
    |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
      η * metricScalarAt g x * Real.sqrt (metricScalarAt g x) *
        Real.sqrt (g.inner x v v)

omit [I.Boundaryless] in
/-- Genuine ambient curvature jets imply the scalar differential estimate,
with a specified dimensional contraction constant and η≥2. -/
theorem spatialScalarDifferentialBound_of_curvDerivNorm [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (C : ℝ)
    (hpos : ∀ x, 0 < metricScalarAt g x)
    (hRm : ∀ x, curvDerivNorm 1 g x ≤ C * (metricScalarAt g x) ^ ((3 : ℝ) / 2)) :
    SpatialScalarDifferentialBound g (max 2 ((Module.finrank ℝ E : ℝ)^3*C)) := by
  intro x v
  have hg := scalar_gradient_inner_le_nablaRm g x v
  rw [inner_gradientFun,mvfderiv_real_eq_mfderiv] at hg
  have hnorm : Real.sqrt (Tensor0SBundle.normSq0S g x 5
      (iterCov g 4 (metricRm04 g) 1 x)) = curvDerivNorm 1 g x := by
    rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]
  rw [hnorm] at hg
  have hpow : (metricScalarAt g x) ^ ((3 : ℝ) / 2) =
      metricScalarAt g x * Real.sqrt (metricScalarAt g x) := by
    rw [show (3 : ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add (hpos x),Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hb := hRm x
  rw [hpow] at hb
  have hc := le_max_right 2 ((Module.finrank ℝ E : ℝ)^3*C)
  calc
    _ ≤ (Module.finrank ℝ E : ℝ)^3 * curvDerivNorm 1 g x *
        Real.sqrt (g.inner x v v) := hg
    _ ≤ (Module.finrank ℝ E : ℝ)^3 *
        (C * (metricScalarAt g x*Real.sqrt (metricScalarAt g x))) *
          Real.sqrt (g.inner x v v) := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.sqrt_nonneg _)
    _ ≤ max 2 ((Module.finrank ℝ E : ℝ)^3*C) * metricScalarAt g x *
        Real.sqrt (metricScalarAt g x) * Real.sqrt (g.inner x v v) := by
      nlinarith [mul_le_mul_of_nonneg_right hc
        (show 0 ≤ metricScalarAt g x*Real.sqrt (metricScalarAt g x)*
          Real.sqrt (g.inner x v v) by
          exact mul_nonneg (mul_nonneg (hpos x).le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))]

/-- The exact scalar estimate is natural under actual local metric pullback. -/
theorem SpatialScalarDifferentialBound.localPull
    (g : SmoothRiemannianMetric J N) (Φ : M → N) (hΦ : IsLocalDiffeomorph I J ∞ Φ)
    {η : ℝ} (hg : SpatialScalarDifferentialBound g η) :
    SpatialScalarDifferentialBound (localPullMetric g Φ hΦ) η := by
  intro x v
  have hfun : metricScalarAt (localPullMetric g Φ hΦ) = (metricScalarAt g) ∘ Φ := by
    funext y
    exact metricScalarAt_localPull g Φ hΦ y
  rw [hfun,mfderiv_comp_apply x
    ((metricScalar_smooth g).mdifferentiable (by simp) _)
    (hΦ.contMDiff.mdifferentiable (by simp) _) v]
  simpa only [Function.comp_apply,localPullMetric_inner] using hg (Φ x) (mfderiv I J Φ x v)

/-- Actual cross-model smooth isometries preserve the scalar estimate. -/
theorem SpatialScalarDifferentialBound.pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) {η : ℝ}
    (hg : SpatialScalarDifferentialBound g η) :
    SpatialScalarDifferentialBound (Diffeomorph.pullbackMetricCross g Φ) η := by
  have heq : Diffeomorph.pullbackMetricCross g Φ = localPullMetric g Φ Φ.isLocalDiffeomorph := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetricCross_inner,localPullMetric_inner]
  rw [heq]
  exact SpatialScalarDifferentialBound.localPull g Φ Φ.isLocalDiffeomorph hg

-- Product tangent fibers use their model-space norm during simplification.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction to a genuine Euclidean-line product factor preserves η. -/
theorem SpatialScalarDifferentialBound.factor_of_product_real
    (g : SmoothRiemannianMetric I M) {η : ℝ}
    (hg : SpatialScalarDifferentialBound (g.prod (euclideanMetric (E := ℝ))) η) :
    SpatialScalarDifferentialBound g η := by
  let Φ : M → M × ℝ := fun x => (x,0)
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ Φ := contMDiff_id.prodMk contMDiff_const
  have hscalar : (metricScalarAt (g.prod (euclideanMetric (E := ℝ)))) ∘ Φ =
      metricScalarAt g := by
    funext x
    rw [Function.comp_apply,metricScalarAt_productMetric,
      metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ)) (by simp),add_zero]
  intro x v
  have hD : mfderiv I (I.prod 𝓘(ℝ, ℝ)) Φ x v = (v,0) := by
    change mfderiv I (I.prod 𝓘(ℝ, ℝ)) (fun y => (id y, (0 : ℝ))) x v = (v,0)
    rw [mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const]
    simp only [mfderiv_id,mfderiv_const]
    rfl
  have hder := mfderiv_comp_apply x
    ((metricScalar_smooth (g.prod (euclideanMetric (E := ℝ)))).mdifferentiable (by simp) _)
    (hΦ.mdifferentiable (by simp) _) v
  rw [hscalar,hD] at hder
  rw [hder]
  have hb := hg (x,0) (v,0)
  have hin : (g.prod (euclideanMetric (E := ℝ))).inner (x,0) (v,0) (v,0) =
      g.inner x v v := by
    rw [SmoothRiemannianMetric.prod_inner]
    change g.inner x v v + (euclideanMetric (E := ℝ)).inner 0 0 0 = g.inner x v v
    simp
  rw [hin,metricScalarAt_productMetric,
    metricScalarAt_eq_zero_of_finrank_le_one (euclideanMetric (E := ℝ)) (by simp),add_zero] at hb
  exact hb

section UniversalCover
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian.Topology
variable [LocallyPathConnectedSpace M]
  [SemilocallySimplyConnectedSpace M] [Inhabited M]

/-- The estimate lifts to the genuine universal-cover metric. -/
theorem SpatialScalarDifferentialBound.universalCover
    (g : SmoothRiemannianMetric I M) {η : ℝ} (hg : SpatialScalarDifferentialBound g η) :
    SpatialScalarDifferentialBound (UniversalCover.liftedMetric g) η := by
  rw [universalCover_liftedMetric_eq_localPull]
  exact SpatialScalarDifferentialBound.localPull g UniversalCover.proj
    (UniversalCover.proj_localDiffeo (I := I)) hg
end UniversalCover
end RicciFlow.VolumeDichotomy
