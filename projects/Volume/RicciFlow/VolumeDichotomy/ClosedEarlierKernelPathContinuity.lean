/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingPoleKernelTimeVelocity

/-! # Joint continuity of the earlier ordinary-kernel derivative along a regular path -/
noncomputable section
open Set Filter Metric Bamler Bamler.MetricFlow RicciFlow.Analysis.Calculus
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

set_option maxHeartbeats 2000000 in
-- Both pole variables enter the native mixed-jet continuity on one reflected cylinder.
/-- The earlier path derivative of the native reflected representation varies continuously
as the later pole and the earlier curve parameter both vary. Only continuity is required
of the path of later poles. The full reflected time derivative contributes with a minus sign. -/
theorem closedChart_continuousAt_earlier_kernel_path_derivative (C : F.ChartCylinder)
    (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (X : ℝ → F.SpaceTime) (γ w : ℝ → C.chart.Coord) {d s r : ℝ}
    (hx : ContinuousAt X d) (hp : C.τ₂ < (X d).time) (hr : r < C.radius)
    (ht : -s ∈ Ioo (-C.τ₁) (-C.τ₀)) (hy : γ s ∈ ball C.ballCenter r)
    (vel : ∀ᶠ b in 𝓝 s, HasDerivAt γ (w b) b) (hw : ContinuousAt w s) :
    ContinuousAt (fun q : ℝ × ℝ => deriv (fun b => C.rep (X q.1) (-b) (γ b)) q.2) (d,s) := by
  let q : ℝ × ℝ := (d,s)
  let P (z : ℝ × ℝ) := X z.1
  let V (z : ℝ × ℝ) := (-z.2,γ z.2)
  let D := Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r
  have hP : Tendsto P (𝓝 q) (𝓝 (X d)) := hx.comp continuous_fst.continuousAt
  have hγ : ContinuousAt γ s := (mem_of_mem_nhds vel).continuousAt
  have hV : Tendsto V (𝓝 q) (𝓝 (-s,γ s)) :=
    (continuous_snd.continuousAt.neg.prodMk (hγ.comp continuous_snd.continuousAt) :
      ContinuousAt V q)
  have hv : Tendsto V (𝓝 q) (𝓝[D] (-s,γ s)) := tendsto_nhdsWithin_iff.mpr
    ⟨hV,hV.eventually (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (closedBall_mem_nhds_of_mem hy))⟩
  have hT : Tendsto (fun z : ℝ × ℝ => deriv (fun b => C.rep (X z.1) b (γ z.2)) (-z.2))
      (𝓝 q) (𝓝 (deriv (fun b => C.rep (X d) b (γ s)) (-s))) :=
    closedChart_moving_kernel_time_derivative C hI past hr P hp hP V (q := (-s,γ s)) ht
    (ball_subset_closedBall hy) hv
  have hY : Tendsto (fun z : ℝ × ℝ => fderiv ℝ (C.rep (X z.1) (-z.2)) (γ z.2) (w z.2))
      (𝓝 q) (𝓝 (fderiv ℝ (C.rep (X d) (-s)) (γ s) (w s))) :=
    closedChart_moving_kernel_spatial_derivative C hI past hr P hp hP V (q := (-s,γ s))
    (fun z => w z.2) (hw.comp continuous_snd.continuousAt) ⟨Ioo_subset_Icc_self ht,
      ball_subset_closedBall hy⟩ hv
  let Dk (z : ℝ × ℝ) := -deriv (fun b => C.rep (X z.1) b (γ z.2)) (-z.2) +
    fderiv ℝ (C.rep (X z.1) (-z.2)) (γ z.2) (w z.2)
  have hD : ContinuousAt Dk q := hT.neg.add hY
  have lag : ∀ᶠ z in 𝓝 q, C.τ₂ < (X z.1).time.val := hP.eventually (C.eventually_lt_time hp)
  have domain : ∀ᶠ z in 𝓝 q, V z ∈ Ioo (-C.τ₁) (-C.τ₀) ×ˢ ball C.ballCenter r :=
    hV.eventually (prod_mem_nhds (isOpen_Ioo.mem_nhds ht) (isOpen_ball.mem_nhds hy))
  have velocity : ∀ᶠ z in 𝓝 q, HasDerivAt γ (w z.2) z.2 :=
    (continuous_snd.tendsto q).eventually vel
  apply hD.congr
  filter_upwards [lag,domain,velocity] with z hlag iz dz
  exact (closedChart_hasDerivAt_kernel_on_earlier_path C hI past (X z.1) hlag γ
    iz.1 (C.closedBall_subset ((closedBall_subset_closedBall hr.le) (ball_subset_closedBall iz.2)))
    dz).deriv.symm

end RicciFlow.VolumeDichotomy
