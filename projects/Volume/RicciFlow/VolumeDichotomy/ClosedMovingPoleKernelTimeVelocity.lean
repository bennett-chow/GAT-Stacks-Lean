/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingPoleKernelSpatialVelocity

/-! # The actual earlier time and space derivatives at moving ordinary kernel poles -/
noncomputable section
open Set Filter Metric Bamler Bamler.MetricFlow RicciFlow.Analysis.Calculus
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- In the interior of the reflected time window the ordinary earlier time derivative
is continuous when the later pole, earlier time and earlier spatial point vary jointly. -/
theorem closedChart_moving_kernel_time_derivative (C : F.ChartCylinder)
    (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ} (hr : r < C.radius)
    {α : Type*} {l : Filter α} (x : α → F.SpaceTime) {p : F.SpaceTime} (hp : C.τ₂ < p.time)
    (hx : Tendsto x l (𝓝 p)) (z : α → ℝ × C.chart.Coord) {q : ℝ × C.chart.Coord}
    (qt : q.1 ∈ Ioo (-C.τ₁) (-C.τ₀)) (qy : q.2 ∈ closedBall C.ballCenter r)
    (hz : Tendsto z l (𝓝[Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r] q)) :
    Tendsto (fun i => deriv (fun t => C.rep (x i) t (z i).2) (z i).1) l
      (𝓝 (deriv (fun t => C.rep p t q.2) q.1)) := by
  have h := closedChart_moving_kernel_mixed_jet C hI past hr 1 0 x hp hx z
    ⟨Ioo_subset_Icc_self qt,qy⟩ hz
  have eval := h.eval (tendsto_const_nhds (x := fun _ : Fin 0 => (0 : C.chart.Coord)))
  simp only [mixedJet,iteratedFDeriv_zero_apply,iteratedDerivWithin_one,
    derivWithin_of_mem_nhds (Icc_mem_nhds qt.1 qt.2)] at eval
  apply eval.congr'
  have ft := continuous_fst.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hz)
  filter_upwards [ft.eventually (isOpen_Ioo.mem_nhds qt)] with i hi
  exact derivWithin_of_mem_nhds (Icc_mem_nhds hi.1 hi.2)

/-- The derivative of the ordinary conjugate kernel along a moving earlier spatial
point uses minus its reflected time derivative and its genuine spatial directional derivative. -/
theorem closedChart_hasDerivAt_kernel_on_earlier_path (C : F.ChartCylinder)
    (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (p : F.SpaceTime) (hp : C.τ₂ < p.time) (γ : ℝ → C.chart.Coord) {t : ℝ}
    (qt : -t ∈ Ioo (-C.τ₁) (-C.τ₀)) (qy : γ t ∈ C.target) {w : C.chart.Coord}
    (vel : HasDerivAt γ w t) :
    HasDerivAt (fun a => C.rep p (-a) (γ a))
      (-deriv (fun s => C.rep p s (γ t)) (-t) + fderiv ℝ (C.rep p (-t)) (γ t) w) t := by
  let G := Function.uncurry (C.rep p)
  let q := (-t,γ t)
  let D := fderiv ℝ G q
  have diff : DifferentiableAt ℝ G q := ((C.contDiffOn_rep hI past hp).contDiffAt
    (prod_mem_nhds (Icc_mem_nhds qt.1 qt.2) (C.isOpen_target.mem_nhds qy))).differentiableAt
    (by simp)
  have der : HasFDerivAt G D q := diff.hasFDerivAt
  have time : HasDerivAt (fun a => C.rep p a (γ t)) (D (1,0)) (-t) :=
    der.comp_hasDerivAt (f := fun a => (a,γ t)) (-t)
      ((hasDerivAt_id (-t)).prodMk (hasDerivAt_const _ _))
  have fixed : HasDerivAt (fun a => C.rep p (-t) (γ a)) (D (0,w)) t :=
    der.comp_hasDerivAt (f := fun a => (-t,γ a)) t ((hasDerivAt_const _ _).prodMk vel)
  have spatial : DifferentiableAt ℝ (C.rep p (-t)) (γ t) :=
    diff.comp (f := fun a => (-t,a)) (γ t) ((differentiableAt_const _).prodMk differentiableAt_id)
  have sp := spatial.hasFDerivAt.comp_hasDerivAt t vel
  have along := der.comp_hasDerivAt (f := fun a => (-a,γ a)) t ((hasDerivAt_id t).neg.prodMk vel)
  have split : D (-1,w) = -(D (1,0)) + D (0,w) := by
    rw [← map_neg,← map_add]
    congr 1
    ext <;> simp
  rw [time.deriv,← fixed.unique sp,← split]
  exact along

end RicciFlow.VolumeDichotomy
