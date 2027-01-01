/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartPresentation
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity

/-! # Actual distinguished heat densities on one common convergence chart

Bamler II, revised Theorem 9.21(a),(f), with the original closed source rows
in Appendix B. All source poles occur at the same terminal time. The
chartwise argument works directly on their closed time intervals.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy
namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (D : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private theorem rowOrdConnected (full : Q.times = Iic h) :
    ∀ o, (D.poleRows o).times.OrdConnected
  | none => by change Q.times.OrdConnected; rw [full]; exact ordConnected_Iic
  | some _ => ordConnected_Icc

private theorem rowTerminal (full : Q.times = Iic h) :
    ∀ o, IsGreatest (D.poleRows o).times h
  | none => by change IsGreatest Q.times h; rw [full]; exact isGreatest_Iic
  | some n => D.rowGreatest n

/-- On a prescribed atlas member, the native distinguished densities converge
on its interior. The argument uses the original correspondence convergence
and the conjugate-flow clause of this very member. -/
theorem original_convergence_chart_density (full : Q.times = Iic h)
    (K : ConvergenceChart D.poleRows D.comparison ∅) :
    let v (o : Option ℕ) := nonterminalDensity (D.rowOrdConnected full o) (D.poleRows o).conjugate
    CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
      (fun n => pullFun (K.chart n) (K.toCarrier n) (v (some n))) (pullFun K.lim id (v none)) := by
  intro v
  have hconv := D.converges.conjugateFlowConvergesWithinOnCompacts
  refine CInfLocConvergesOn.of_forall_lt isOpen_interior fun t₀ ht₀ =>
    K.conjugateTendsto_self (fun _ => t₀) tendsto_const_nhds
      (fun o => (D.poleRows o).conjugate.restrict (D.poleRows o).flow inter_subset_left) v ∅
      (conjugateFlowConvergesWithinOnCompacts_truncate hconv t₀) ?_
  intro o
  apply isChartDensityBefore_nonterminalDensity
  intro tm htm
  rw [← (D.rowTerminal full o).unique htm]
  exact (D.rowTerminal full none).2 (K.lim.times_subset (interior_subset ht₀))

open Classical in
/-- The fixed-time map into the original closed manifold uses the stage's
native support inclusion. Early stages outside this chart time are assigned
their pole, which never enters the convergence statement on the tail. -/
def originalStageSliceMap (K : ConvergenceChart D.poleRows D.comparison ∅)
    (t : ℝ) (ht : t < h) (i : ℕ) (y : K.lim.Carrier) : N :=
  if hs : t ∈ (K.chart i).times then
    closedActualSliceCoordinates hh (D.depth i) (D.metric i) (D.ricciFlow i) (D.pole i)
      (K.chart i) ⟨t, hs⟩ ht (K.toCarrier i y)
  else D.pole i

/-- Locally uniform convergence of the actual scalar densities on the same
stage maps as the metric comparison. The limit density is attached to the
given target probability and target chart. -/
theorem actual_sliceKernelDensity_tendsto_on_convergence_chart
    (full : Q.times = Iic h) (K : ConvergenceChart D.poleRows D.comparison ∅)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (htop : t < h) :
    TendstoLocallyUniformly
      (fun i y => D.sliceKernelDensity t i (D.originalStageSliceMap K t htop i y))
      (fun y => nonterminalDensity (D.rowOrdConnected full none) Q.conjugate
        (K.lim.toSpaceTime (y, ⟨t, interior_subset ht⟩))) atTop := by
  let v (o : Option ℕ) := nonterminalDensity (D.rowOrdConnected full o) (D.poleRows o).conjugate
  have hc := (D.original_convergence_chart_density full K).1.comp
    (fun y : K.lim.Carrier => (t, y)) (t := univ) (fun _ _ => ht)
    (continuous_const.prodMk continuous_id).continuousOn
  have hc' := tendstoLocallyUniformlyOn_univ.mp hc
  have hdepth := (tendsto_natCast_atTop_atTop.comp D.depth_tendsto :
    Tendsto (fun i => (D.depth i : ℝ)) atTop atTop)
  apply (hc'.congr_inseparable ?_).congr_right
  · intro y
    simp [SmoothConvergence.pullFun, interior_subset ht]
  · filter_upwards [K.eventually_embedding, hdepth.eventually (eventually_gt_atTop (-t))]
      with i he hd
    change -t < (D.depth i : ℝ) at hd
    intro y
    have hm : t ∈ (K.chart i).times := he.1 (interior_subset ht)
    have ho : t ∈ (K.chart i).openTimes :=
      ⟨hm, mem_nhdsWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp ht) he.1)⟩
    have htime : ¬ IsGreatest (D.poleRows (some i)).times t :=
      fun hh' => htop.ne ((D.rowGreatest i).unique hh').symm
    apply Inseparable.of_eq
    simp only [Function.comp_apply, SmoothConvergence.pullFun, dite_eq_left hm,
      originalStageSliceMap]
    have h := closedActualSliceChart_density_eq hh (D.depth i) (D.metric i) (D.ricciFlow i)
      (D.pole i) (K.chart i) ⟨t, hm⟩ htop (by change -((D.depth i : ℝ) + 1) < t; linarith)
      (continuous_nonterminalDensity (D.rowOrdConnected full (some i)) _ (K.chart i) ho htime)
      (fun a => nonterminalDensity_nonneg _ _ _) (comap_eq_withDensity_nonterminalDensity
        (D.rowOrdConnected full (some i)) _ (K.chart i) ho htime) (K.toCarrier i y)
    exact h

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
