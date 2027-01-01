/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientTwoPointKernel
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # Smooth earlier-variable comparison of the actual kernel with moving later poles

Theorem 9.21(e) compares the backward heat densities of converging points.
On an original strict-past chart each such density is the ordinary two-point kernel
of that closed row. Each compact before the limiting pole has its own strict time margin.
-/
noncomputable section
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

/-- All spatial and temporal derivatives in the earlier chart variable converge
on compact sets separated in time from the limiting pole. The later poles may
move in both space and time on the original correspondence. -/
theorem original_strict_past_actual_kernel_smooth_before_moving_pole (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (J : Set ℝ),
      C.PointConvergesWithin (fun o => (extend x xs o).time) (fun o => (extend x xs o).point) J →
      CInfLocConvergesOn (n := K.lim.dim)
        {z | z.1 ∈ interior K.lim.times ∧ z.1 < (x.time : ℝ)}
        (fun i => pullFun (K.chart i) (K.toCarrier i) (fun z =>
          heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
            (P.ricciFlow (σ i)).locallySmooth (xs i).point.val (xs i).time z.point.val z.time))
        (pullFun K.lim id ((R none).flow.regularPartHeatKernel x)) := by
  classical
  intro R C x xs J hx
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  let S := {q : ℝ × K.lim.Carrier | q.1 ∈ interior K.lim.times ∧ q.1 < (x.time : ℝ)}
  have hS : IsOpen S := (isOpen_interior.preimage continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)
  have setting := (P.original_strict_past_setting full hH).comp_strictMono hσ
  have native := K.heatKernel_tendsto setting x xs J hx
  refine CInfLocConvergesOn.congr_eventually hS native ?_ (fun _ _ => rfl)
  intro D hD hcomp
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, isOpen_empty, Subset.rfl, .of_forall fun _ => eqOn_empty _ _⟩
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨c, hpc, hc⟩ := exists_between (hD hp).2
  let O := {q : ℝ × K.lim.Carrier | q.1 ∈ interior K.lim.times ∧ q.1 < c}
  refine ⟨O, (isOpen_interior.preimage continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const), fun q hq => ⟨(hD hq).1,
      (hmax hq).trans_lt hpc⟩, ?_⟩
  have hT := ((MetricFlow.Correspondence.pointConvergesWithin_iff C _ _ J).mp hx).1
  have hlate : ∀ᶠ i in atTop, c < ((xs i).time : ℝ) := hT.eventually (Ioi_mem_nhds hc)
  filter_upwards [P.original_strict_past_source_two_point_kernel σ K,
    K.eventually_embedding, hlate] with i hi he ht q hq
  have hq' := he.1 (interior_subset hq.1)
  simp only [SmoothConvergence.pullFun, dite_eq_left hq']
  exact (hi (xs i) q.1 hq.1 (hq.2.trans ht) hq' (K.toCarrier i q.2)).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
