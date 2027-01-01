/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedChartLocalTranslations
import DifferentialGeometry.Geometry.Operator.Pullback

/-! # Comparing an intrinsic gradient trajectory with the prescribed chart flow

Local uniqueness compares trajectories through the same point in the chart
and the slice. The pole path need only be supplied in the ambient smooth slice.
-/
noncomputable section
open Set Filter Function DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Near any time at which the prescribed chart contains the pole, the
actual slice gradient trajectory agrees with an image of a trajectory for
the chart pullback metric and the very same height. -/
theorem closedLine_lift_gradient_trajectory_near_chart_time
    {d n : ℕ} {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
    [IsManifold (𝓡 d) ∞ M] [IsManifold (𝓡 n) ∞ V] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) V) (u : V → ℝ) (su : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u)
    (e : M → V) (he : IsLocalDiffeomorph (𝓡 d) (𝓡 n) ∞ e) {q : ℝ} (γ : ℝ → V)
    (curve : IsMIntegralCurveAt γ (gradientFun g u) q) (p : M) (hp : e p = γ q) :
    ∃ η : ℝ → M, η q = p ∧ IsMIntegralCurveAt η
      (gradientFun (localPullMetric g e he) (u ∘ e)) q ∧ γ =ᶠ[𝓝 q] e ∘ η := by
  let m := localPullMetric g e he
  let f := u ∘ e
  have sf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f := su.comp he.contMDiff
  obtain ⟨η,hη,sol⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (I := 𝓡 d) (v := gradientFun m f) q ((gradientFun_contMDiffAt m (sf p)).of_le (by simp))
  have push (y : M) : mfderiv (𝓡 d) (𝓡 n) e y (gradientFun m f y) = gradientFun g u (e y) := by
    rw [show gradientFun m f y = _ from gradientFun_localPull g e he u y
      (su.mdifferentiableAt (by simp)), ← he.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have image : IsMIntegralCurveAt (e ∘ η) (gradientFun g u) q := by
    filter_upwards [sol] with t ht
    have der := ((he.contMDiff (η t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t ht
    apply der.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro c
    change mfderiv (𝓡 d) (𝓡 n) e (η t)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) t c) • gradientFun m f (η t)) =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) t c) • gradientFun g u (e (η t))
    rw [map_smul,push]
  refine ⟨η,hη,sol,?_⟩
  apply isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    ((gradientFun_contMDiffAt g (su (γ q))).of_le (by simp)) curve image
  exact hp.symm.trans (congrArg e hη).symm

/-- If an observable is constant along gradient trajectories in the covering
charts, it is constant along actual slice trajectories throughout any closed
parameter interval contained in their domain. The observable itself can be
defined by an integral over another time slice. -/
theorem closedLine_observable_constant_on_intrinsic_trajectory
    {n : ℕ} {V : Type*} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin n)) V]
    [IsManifold (𝓡 n) ∞ V] (g : SmoothRiemannianMetric (𝓡 n) V)
    (u : V → ℝ) (su : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u) (H : V → ℝ)
    {ι : Type*} (d : ι → ℕ) (W : ι → Type*) [∀ i, TopologicalSpace (W i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin (d i))) (W i)]
    [∀ i, IsManifold (𝓡 (d i)) ∞ (W i)] [∀ i, T2Space (W i)] (e : ∀ i, W i → V)
    (he : ∀ i, IsLocalDiffeomorph (𝓡 (d i)) (𝓡 n) ∞ (e i))
    (cover : ∀ x : V, ∃ i, x ∈ range (e i))
    (chart : ∀ i (η : ℝ → W i) (q : ℝ), IsMIntegralCurveAt η
      (gradientFun (localPullMetric g (e i) (he i)) (u ∘ e i)) q →
      ∀ᶠ t in 𝓝 q, H (e i (η t)) = H (e i (η q)))
    (γ : ℝ → V) {J : Set ℝ} (hJ : IsOpen J) (curve : IsMIntegralCurveOn γ (gradientFun g u) J)
    {a b : ℝ} (hab : a ≤ b) (segment : Icc a b ⊆ J) : H (γ a) = H (γ b) := by
  have zero (q : ℝ) (hq : q ∈ Icc a b) : HasDerivAt (H ∘ γ) 0 q := by
    obtain ⟨i,p,hit⟩ := cover (γ q)
    obtain ⟨η,base,sol,agree⟩ := closedLine_lift_gradient_trajectory_near_chart_time g u su
      (e i) (he i) γ (curve.isMIntegralCurveAt (hJ.mem_nhds (segment hq))) p hit
    apply (hasDerivAt_const q (H (γ q))).congr_of_eventuallyEq
    filter_upwards [agree,chart i η q sol] with t ht eq
    calc
      H (γ t) = H (e i (η t)) := congrArg H ht
      _ = H (e i (η q)) := eq
      _ = H (γ q) := congrArg H ((congrArg (e i) base).trans hit)
  have dist := norm_image_sub_le_of_norm_deriv_le_segment' (C := (0 : ℝ))
    (fun q hq => (zero q hq).hasDerivWithinAt)
    (fun q _ => (norm_zero : ‖(0 : ℝ)‖ = 0).le) b (right_mem_Icc.mpr hab)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at dist
  exact dist.symm

end RicciFlow.VolumeDichotomy
