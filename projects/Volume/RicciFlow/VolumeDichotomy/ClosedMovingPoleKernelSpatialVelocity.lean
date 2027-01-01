/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelContinuity
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Earlier kernel derivatives when the later pole and the evaluation point both move

Bamler II, Theorem 9.12(f), supplies uniform convergence of the earlier
mixed derivatives as the pole moves. On a separated cylinder this also
controls the spatial derivative in a moving tangent direction.
-/
noncomputable section
open Set Filter Metric Bamler Bamler.MetricFlow RicciFlow.Analysis.Calculus
open scoped Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- All earlier derivatives of the genuine regular kernel converge with
simultaneously varying later pole, earlier time and spatial point. -/
theorem closedChart_moving_kernel_mixed_jet (C : F.ChartCylinder)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {r : ℝ} (hr : r < C.radius) (k m : ℕ) {α : Type*} {l : Filter α}
    (x : α → F.SpaceTime) {p : F.SpaceTime} (hp : C.τ₂ < p.time) (hx : Tendsto x l (𝓝 p))
    (z : α → ℝ × C.chart.Coord) {q : ℝ × C.chart.Coord} :
    let D := Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r
    q ∈ D → Tendsto z l (𝓝[D] q) →
      Tendsto (fun i => mixedJet (-C.τ₁) (-C.τ₀) k m (C.rep (x i)) (z i).1 (z i).2)
        l (𝓝 (mixedJet (-C.τ₁) (-C.τ₀) k m (C.rep p) q.1 q.2)) := by
  intro D hq hz
  let A (v : F.SpaceTime) (w : ℝ × C.chart.Coord) :=
    mixedJet (-C.τ₁) (-C.τ₀) k m (C.rep v) w.1 w.2
  have unif : TendstoUniformlyOn (fun i => A (x i)) (A p) l D := fun U hU =>
    hx.eventually (C.tendstoUniformlyOn_mixedJet hI hIl hr hp k m U hU)
  have cont : ContinuousOn (A p) D :=
    ((contDiffOn_mixedJet (neg_lt_neg C.lt₀₁) C.isOpen_target (C.contDiffOn_rep hI hIl hp)
      k m).continuousOn).mono (prod_mono Subset.rfl
        ((closedBall_subset_closedBall hr.le).trans C.closedBall_subset))
  exact unif.tendsto_comp (cont q hq) hz

/-- On the same data, the first spatial derivative is evaluated on a varying
vector. This is the coordinate form of the velocity in the compact-test
identity along a later-pole trajectory. -/
theorem closedChart_moving_kernel_spatial_derivative (C : F.ChartCylinder)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {r : ℝ} (hr : r < C.radius) {α : Type*} {l : Filter α}
    (x : α → F.SpaceTime) {p : F.SpaceTime} (hp : C.τ₂ < p.time) (hx : Tendsto x l (𝓝 p))
    (z : α → ℝ × C.chart.Coord) {q : ℝ × C.chart.Coord}
    (v : α → C.chart.Coord) {V : C.chart.Coord} (hv : Tendsto v l (𝓝 V)) :
    let D := Icc (-C.τ₁) (-C.τ₀) ×ˢ closedBall C.ballCenter r
    q ∈ D → Tendsto z l (𝓝[D] q) →
      Tendsto (fun i => fderiv ℝ (C.rep (x i) (z i).1) (z i).2 (v i)) l
        (𝓝 (fderiv ℝ (C.rep p q.1) q.2 V)) := by
  intro D hq hz
  have h := closedChart_moving_kernel_mixed_jet C hI hIl hr 0 1 x hp hx z hq hz
  have hv' : Tendsto (fun i (_ : Fin 1) => v i) l (𝓝 fun _ => V) :=
    tendsto_pi_nhds.mpr fun _ => hv
  simpa only [mixedJet, iteratedDerivWithin_zero, iteratedFDeriv_one_apply] using! h.eval hv'

end RicciFlow.VolumeDichotomy
