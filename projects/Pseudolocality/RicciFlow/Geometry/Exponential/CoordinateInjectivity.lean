/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicInjectivity
import RicciFlow.Analysis.Calculus.NearIdentityInjective

/-! # Actual coordinate exponentials give canonical intrinsic radius bounds -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A half-Euclidean lower metric bound puts the intrinsic tangent ball of
radius R inside the coordinate ball of radius 2R. Injectivity of the actual
coordinate exponential there gives the same canonical intrinsic radius bound. -/
theorem le_intrinsicInjectivityRadiusOf_of_coordinate_exp_injOn
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    (F : E ≃L[ℝ] TangentSpace I p) (χ : M → E) {R : ℝ} (hR : 0 < R)
    (hlower : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner p (F v) (F v))
    (hinj : InjOn (fun v : E => χ (expMap g p (F v))) (Metric.closedBall 0 (2 * R))) :
    ENNReal.ofReal R ≤ intrinsicInjectivityRadiusOf g hcomplete p := by
  apply le_intrinsicInjectivityRadiusOf_of_expMap_injOn
  intro v hv w hw heq
  have hball (z : TangentSpace I p)
      (hz : ENNReal.ofReal (Real.sqrt (g.inner p z z)) < ENNReal.ofReal R) :
      F.symm z ∈ Metric.closedBall (0 : E) (2 * R) := by
    have hlow := hlower (F.symm z)
    rw [F.apply_symm_apply] at hlow
    have hnon : 0 ≤ g.inner p z z :=
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg _)).trans hlow
    have hsq := Real.sq_sqrt hnon
    have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).mp hz
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [Real.sqrt_nonneg (g.inner p z z), norm_nonneg (F.symm z)]
  apply F.symm.injective
  apply hinj (hball v hv) (hball w hw)
  simpa only [F.apply_symm_apply] using congrArg χ heq

/-- Uniform derivative convergence of the actual coordinate exponentials to
identity forces canonical injectivity greater than L, with the explicit
margin L+1. The changing source manifolds and tangent identifications are
retained; this is the final consumer of the coordinate convergence producer. -/
theorem eventually_intrinsicInjectivityRadiusOf_gt_of_coordinate_fderiv
    (P : ℕ → Type*) [∀ i, TopologicalSpace (P i)] [∀ i, ChartedSpace H (P i)]
    [∀ i, IsManifold I ∞ (P i)] [∀ i, T2Space (P i)] [∀ i, SigmaCompactSpace (P i)]
    (g : ∀ i, SmoothRiemannianMetric I (P i))
    (hcomplete : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, P i)
    (F : ∀ i, E ≃L[ℝ] TangentSpace I (p i)) (χ : ∀ i, P i → E)
    {L : ℝ} (hL : 0 < L)
    (hlower : ∀ᶠ i in atTop, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (g i).inner (p i) (F i v) (F i v))
    (hd : ∀ᶠ i in atTop, ∀ v ∈ Metric.closedBall (0 : E) (2 * (L + 1)),
      DifferentiableAt ℝ (fun w : E => χ i (expMap (g i) (p i) (F i w))) v)
    (hconv : TendstoUniformlyOn
      (fun i v => fderiv ℝ (fun w : E => χ i (expMap (g i) (p i) (F i w))) v)
      (fun _ => ContinuousLinearMap.id ℝ E) atTop (Metric.closedBall 0 (2 * (L + 1)))) :
    ∀ᶠ i in atTop,
      ENNReal.ofReal (L + 1) ≤ intrinsicInjectivityRadiusOf (g i) (hcomplete i) (p i) ∧
      ENNReal.ofReal L < intrinsicInjectivityRadiusOf (g i) (hcomplete i) (p i) := by
  have hi := RicciFlow.Analysis.eventually_injOn_with_lower_bound_of_uniform_fderiv
    (convex_closedBall (0 : E) (2 * (L + 1))) hd hconv
  filter_upwards [hi, hlower] with i hii hli
  have hb := le_intrinsicInjectivityRadiusOf_of_coordinate_exp_injOn
    (g i) (hcomplete i) (p i) (F i) (χ i) (by linarith : 0 < L + 1) hli hii.1
  exact ⟨hb, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hL.le).mpr (by linarith)).trans_le hb⟩

end RicciFlow.Geometry.Exponential
