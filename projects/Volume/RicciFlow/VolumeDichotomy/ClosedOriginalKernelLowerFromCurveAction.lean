/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRegularTrajectoryIntegrated
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowTwoPointKernel
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls
import RicciFlow.VolumeDichotomy.PengLuInteriorCompactness

/-! # A lower bound for the selected two-point heat kernel along bounded-energy curves -/
noncomputable section
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature RicciFlow.Bamler.Entropy RicciFlow.Geometry
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The original closed kernel has a pointwise lower bound between the endpoints
of any backward comparison curve with uniformly bounded scalar plus kinetic energy. -/
theorem original_kernel_lower_along_bounded_energy_curve
    (i : ℕ) {s t C : ℝ} (start : -((P.depth i : ℝ) + 1) ≤ t) (gap : t < s) (last : s ≤ h)
    (γ : ℝ → N) (cont : Continuous γ) (v : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r))
    (ode : ∀ r ∈ Ico 0 (s - t), HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v r)))
    (energy : ∀ r ∈ Ioo 0 (s - t), metricScalarAt (P.metric i (s - r)) (γ r) +
      (P.metric i (s - r)).inner (γ r) (v r) (v r) ≤ C) :
    Real.exp (-(C*(s - t)/3) - (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(s - t))) ≤
      P.originalKernel i (γ 0) s (γ (s - t)) t := by
  let q := -((P.depth i : ℝ) + 1)
  have before : q < h := start.trans_lt (gap.trans_le last)
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth i) h hh) :=
    {base.metric := P.metric i}
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn before (P.ricciFlow i)
  have slab := (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr before.le) h
    (right_mem_Icc.mpr before.le) before.le
  have window : Ioo q s ⊆ (closedPoleSlab (P.depth i) h hh).regular :=
    fun _ hr => ⟨hr.1,hr.2.trans_le last⟩
  have dur : s-t ∈ Ioc 0 (s-q) := ⟨sub_pos.mpr gap,sub_le_sub_left start s⟩
  have K := P.originalKernel_on_slab i
  have hpot := kernelPotential_backward_curve_le_of_energy_bound S hS window slab K dur last
    (γ 0) γ cont rfl v ode energy
  rw [show s-(s - t) = t by ring] at hpot
  have pos := K.positive t s start gap last (γ 0) (γ (s - t))
  apply (Real.exp_le_exp.mpr ?_).trans (Real.exp_log pos).le
  change -Real.log (P.originalKernel i (γ 0) s (γ (s - t)) t) -
    (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(s - t)) ≤ C*(s - t)/3 at hpot
  linarith only [hpot]

/-- The same lower bound passes to the native regular limit kernel when the curves
with controlled action join the two prescribed embedded endpoints on late rows. -/
theorem original_window_kernel_lower_of_lifted_curve_energy {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K₁ K₂ : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (hpair : HeatKernelPairTendsto K₁ K₂)
    (x : K₁.lim.Carrier) (y : K₂.lim.Carrier) {s t C : ℝ} (hts : t < s)
    (hs : s ∈ K₁.lim.times) (ht : t ∈ interior K₂.lim.times) :
    let T := restrictFamily P.poleRows (Ioo a b) none
    let k := T.flow.regularPartHeatKernel (K₁.lim.toSpaceTime (x, ⟨s, hs⟩))
      (K₂.lim.toSpaceTime (y, ⟨t, interior_subset ht⟩))
    (∀ᶠ i in atTop, ∀ (hs' : s ∈ (K₁.chart i).times) (ht' : t ∈ (K₂.chart i).times),
      ∃ (γ : ℝ → N) (v : (r : ℝ) → TangentSpace 𝓘(ℝ, E) (γ r)),
      Continuous γ ∧ γ 0 = ((K₁.chart i).slice ⟨s,hs'⟩ (K₁.toCarrier i x)).val ∧
      γ (s - t) = ((K₂.chart i).slice ⟨t,ht'⟩ (K₂.toCarrier i y)).val ∧
      (∀ r ∈ Ico 0 (s - t), HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E) γ r
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v r))) ∧
      ∀ r ∈ Ioo 0 (s - t), metricScalarAt (P.metric (σ i) (s - r)) (γ r) +
        (P.metric (σ i) (s - r)).inner (γ r) (v r) (v r) ≤ C) →
    Real.exp (-(C*(s - t)/3) - (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(s - t))) ≤ k := by
  intro T k curves
  let lower := Real.exp (-(C*(s - t)/3) - (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(s - t)))
  by_contra! failure
  have lt : k < lower := failure
  have close := P.original_window_actual_two_point_kernel_converges hbh htimes σ hσ K₁ K₂
    hpair x y hts hs ht (lower-k) (sub_pos.mpr lt)
  have late := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (P.depth_tendsto.comp hσ.tendsto_atTop)
  obtain ⟨i,hi,ci,deep⟩ := (close.and (curves.and (late.eventually_ge_atTop (-t)))).exists
  obtain ⟨si,ti,near⟩ := hi
  obtain ⟨γ,v,cγ,first,last,speed,bounded⟩ := ci si ti
  have bound := P.original_kernel_lower_along_bounded_energy_curve (σ i)
    (show -((P.depth (σ i) : ℝ)+1) ≤ t by linarith only [show -t ≤ (P.depth (σ i) : ℝ) from deep])
    hts (((htimes none).le (K₁.lim.times_subset hs)).2.trans_le hbh).le γ cγ v speed bounded
  rw [first,last] at bound
  change lower ≤ _ at bound
  have strict := (abs_lt.mp near).2
  exact (not_lt_of_ge bound) (by linarith only [strict] : _ < lower)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
