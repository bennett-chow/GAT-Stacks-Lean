/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingPoleKernelSpatialVelocity
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Bundle.TangentSpace

/-! # Intrinsic earlier kernel velocity on a separated regular chart -/
noncomputable section
open Set Filter Metric TopologicalSpace DifferentialGeometry Bamler Bamler.MetricFlow
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The earlier signed gradient derivative of the actual kernel is jointly
continuous in the later pole and the earlier chart point. The coordinate
and tangent vector both vary in the application of Bamler II, Theorem 9.12(f). -/
theorem closedChart_kernel_directional_velocity_continuousOn
    (C : F.ChartCylinder) (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (t : C.chart.times) (ht : (t : ℝ) ∈ Icc C.τ₀ C.τ₁)
    (W : Opens C.chart.Carrier) (hW : (W : Set _) ⊆ (extChartAt (𝓡 C.chart.dim) C.center).source)
    {r : ℝ} (hr : r < C.radius)
    (hball : ∀ y : W, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center y.val) ∈ closedBall C.ballCenter r)
    (g : SmoothRiemannianMetric (𝓡 C.chart.dim) W) (u : W → ℝ)
    (hu : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ) ∞ u) :
    ContinuousOn (fun z : F.SpaceTime × W =>
      mvfderiv (𝓡 C.chart.dim) (fun y : W => F.regularPartHeatKernel z.1
        (C.chart.toSpaceTime (y.val,t))) z.2 (gradientFun g u z.2))
      ({p | C.τ₂ < p.time} ×ˢ univ) := by
  let T := toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
  let c := extChartAt (𝓡 C.chart.dim) C.center
  let θ (y : W) := T (c y.val)
  have hθ : ContMDiff (𝓡 C.chart.dim) 𝓘(ℝ, C.chart.Coord) ∞ θ := by
    apply T.contDiff.contMDiff.comp
    apply contMDiffOn_univ.mp
    apply contMDiffOn_extChartAt.comp contMDiff_subtype_val.contMDiffOn
    intro y _
    change y.val ∈ (chartAt _ C.center).source
    simpa only [extChartAt_source] using hW y.property
  let v (y : W) := tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, C.chart.Coord)) (θ y)
    (mfderiv (𝓡 C.chart.dim) 𝓘(ℝ, C.chart.Coord) θ y (gradientFun g u y))
  have hv : Continuous v := continuous_snd.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, C.chart.Coord)).continuous.comp
      ((hθ.continuous_tangentMap (by simp)).comp (gradientFun_smooth g hu).continuous))
  let S := {p : F.SpaceTime | C.τ₂ < p.time} ×ˢ (univ : Set W)
  have htime : -(t : ℝ) ∈ Icc (-C.τ₁) (-C.τ₀) := ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  let D := Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r
  have memD (y : W) : (-(t : ℝ),θ y) ∈ D := ⟨htime,hball y⟩
  have eqn (p : F.SpaceTime) (hp : C.τ₂ < p.time) (y : W) :
      mvfderiv (𝓡 C.chart.dim) (fun q : W => F.regularPartHeatKernel p
        (C.chart.toSpaceTime (q.val,t))) y (gradientFun g u y) =
        fderiv ℝ (C.rep p (-t)) (θ y) (v y) := by
    have rep : (fun q : W => F.regularPartHeatKernel p (C.chart.toSpaceTime (q.val,t))) =
        C.rep p (-t) ∘ θ := by
      funext q
      dsimp only [θ, Function.comp_apply, ChartCylinder.rep]
      rw [C.chart.reflectedKernelChart_apply,neg_neg, ContinuousLinearEquiv.symm_apply_apply,
        c.left_inv (hW q.property), C.chart.chartValue_of_mem _ t.property]
    have hs : ContDiffOn ℝ ∞ (C.rep p (-t)) C.target :=
      (C.contDiffOn_rep hI hIl hp).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hz => ⟨htime,hz⟩)
    have hyt := C.closedBall_subset (closedBall_subset_closedBall hr.le (hball y))
    have hd := (hs.contDiffAt (C.isOpen_target.mem_nhds hyt)).differentiableAt (by simp)
    rw [rep, mvfderiv_comp_apply y hd.mdifferentiableAt (hθ.mdifferentiable (by simp) y),
      mvfderiv_model_apply_eq_fderiv]
  intro z hz
  have hm : Tendsto (fun q : F.SpaceTime × W => (-(t : ℝ),θ q.2)) (𝓝[S] z) (𝓝[D] (-t,θ z.2)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk
      (hθ.continuous.comp continuous_snd)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      Eventually.of_forall fun q => memD q.2⟩
  have h := closedChart_moving_kernel_spatial_derivative C hI hIl hr Prod.fst hz.1
    (continuous_fst.continuousWithinAt) (fun q : F.SpaceTime × W => (-t,θ q.2))
    (fun q => v q.2) (hv.comp continuous_snd).continuousWithinAt (memD z.2) hm
  change Tendsto (fun q : F.SpaceTime × W =>
    fderiv ℝ (C.rep q.1 (-t)) (θ q.2) (v q.2)) (𝓝[S] z)
    (𝓝 (fderiv ℝ (C.rep z.1 (-t)) (θ z.2) (v z.2))) at h
  rw [← eqn z.1 hz.1 z.2] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (a := z) (s := S)] with q hq
  exact (eqn q.1 hq.1 q.2).symm

end RicciFlow.VolumeDichotomy
