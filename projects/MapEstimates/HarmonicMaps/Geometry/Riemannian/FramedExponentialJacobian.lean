/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.FramedExponentialNormBounds
import HarmonicMaps.Analysis.FiniteDimensional.NormDetBounds
import HarmonicMaps.Analysis.Integration.OrthonormalParametricVolume

/-!
# Quantitative orthonormal Jacobian of the actual normal map

The Gram determinant is the norm determinant of the actual differential
written in an orthonormal target frame. The frame is used only at one point;
its variation and all metric-coordinate derivative bounds are irrelevant.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem orthonormal_density_eq_normDet
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (f : E → M)
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    orthonormalParamDensity g f b x =
      ((normalFrame g (f x)).symm.toLinearMap.comp
        (mfderiv 𝓘(ℝ, E) I f x).toLinearMap : E →ₗ[ℝ] E).normDet := by
  let T : E →ₗ[ℝ] E := (normalFrame g (f x)).symm.toLinearMap.comp
    (mfderiv 𝓘(ℝ, E) I f x).toLinearMap
  have hg : (Matrix.of fun i j => g.inner (f x)
      (mfderiv 𝓘(ℝ, E) I f x (b i)) (mfderiv 𝓘(ℝ, E) I f x (b j))) =
      Matrix.gram ℝ (fun i => T (b i)) := by
    ext i j
    change g.inner (f x) _ _ = ⟪T (b i), T (b j)⟫_ℝ
    rw [← normalFrame_inner g (f x)]
    change g.inner (f x) _ _ = g.inner (f x)
      (normalFrame g (f x) ((normalFrame g (f x)).symm _))
      (normalFrame g (f x) ((normalFrame g (f x)).symm _))
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  change Real.sqrt (Matrix.of fun i j => g.inner (f x)
    (mfderiv 𝓘(ℝ, E) I f x (b i)) (mfderiv 𝓘(ℝ, E) I f x (b j))).det = T.normDet
  rw [hg, ← T.normDet_sq_eq_det_gram b]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using Real.sqrt_sq T.normDet_nonneg

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The orthonormal normal-coordinate Jacobian lies between the dimensional
powers of the actual differential's lower and upper distortion factors. -/
theorem framedExpMap_orthonormalParamDensity_bounds
    [I.Boundaryless] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (p : M) {K R : ℝ}
    (hinj : InjOn (framedExpMap g p) (Metric.ball (0 : E) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hsec : ∀ q ∈ riemannianBallOf g p R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (b : OrthonormalBasis ι ℝ E) (z : E) (hz : z ∈ Metric.ball (0 : E) R) :
    let δ := (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2)
    (1 - δ) ^ Module.finrank ℝ E ≤ orthonormalParamDensity g (framedExpMap g p) b z ∧
      orthonormalParamDensity g (framedExpMap g p) b z ≤
        (1 + δ) ^ Module.finrank ℝ E := by
  let δ := (2 / 5 : ℝ) * (K ^ 2 * ‖z‖ ^ 2)
  have hzn : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hR : 0 < R := (norm_nonneg z).trans_lt hzn
  have hlen : ‖z‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr hzn.le
  have hδ : δ ≤ 1 / 5 := by
    have h := (mul_le_mul_of_nonneg_left hlen (sq_nonneg K)).trans hsmall
    dsimp only [δ]
    linarith
  let T : E →ₗ[ℝ] E := (normalFrame g (framedExpMap g p z)).symm.toLinearMap.comp
    (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z).toLinearMap
  have hnorm (w : E) : ‖T w‖ = Real.sqrt (g.inner (framedExpMap g p z)
      (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w)
      (mfderiv 𝓘(ℝ, E) I (framedExpMap g p) z w)) := by
    rw [← normalFrame_sqrt g (framedExpMap g p z) (T w)]
    change Real.sqrt (g.inner (framedExpMap g p z)
      (normalFrame g (framedExpMap g p z) ((normalFrame g (framedExpMap g p z)).symm _))
      (normalFrame g (framedExpMap g p z) ((normalFrame g (framedExpMap g p z)).symm _))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  have hb := T.normDet_bounds_of_norm_bounds (by linarith : 0 ≤ 1 - δ)
    (fun w => by rw [hnorm]; exact
      (mfderiv_framedExpMap_norm_bounds_of_sectional_bound g p hinj hsmall hsec z hz w).1)
    (fun w => by rw [hnorm]; exact
      (mfderiv_framedExpMap_norm_bounds_of_sectional_bound g p hinj hsmall hsec z hz w).2)
  dsimp only
  rw [orthonormal_density_eq_normDet]
  exact hb

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
