/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowTwoPointKernel
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived
import RicciFlow.Bamler.MetricFlow.ConvergenceChartConjugateShift

/-! # Smooth earlier-variable comparison of the actual kernel with moving later poles

Theorem 9.21(e) compares the backward heat densities of converging points.
On an original open window each such density is the ordinary two-point kernel
of that closed row. A strict time margin works uniformly for the moving poles.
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
theorem original_window_actual_kernel_smooth_before_moving_pole {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    let C := (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
      (Option.map σ)
    ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (J : Set ℝ),
      C.PointConvergesWithin (fun o => (extend x xs o).time) (fun o => (extend x xs o).point) J →
      ∀ c < (x.time : ℝ), CInfLocConvergesOn (n := K.lim.dim)
        {z | z.1 ∈ interior K.lim.times ∧ z.1 < c}
        (fun i => pullFun (K.chart i) (K.toCarrier i) (fun z =>
          heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
            (P.ricciFlow (σ i)).locallySmooth (xs i).point.val (xs i).time z.point.val z.time))
        (pullFun K.lim id ((R none).flow.regularPartHeatKernel x)) := by
  intro R C x xs J hx c hc
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  obtain ⟨hT, hμ⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff C _ _ J).mp hx
  let z (o : Option ℕ) := extend x xs o
  have hI (o : Option ℕ) : (R o).times.OrdConnected := (htimes _).symm ▸ ordConnected_Ioo
  have hl (o : Option ℕ) (t : ℝ) (ht : t ∈ (R o).times) : ∃ s ∈ (R o).times, s < t := by
    have hw : t ∈ Ioo a b := (htimes _).le ht
    obtain ⟨s, has, hst⟩ := exists_between hw.1
    exact ⟨s, (htimes _).ge ⟨has, hst.trans hw.2⟩, hst⟩
  have H := K.conjugateTendsto_self (fun o => ((z o).time : ℝ)) hT
    (fun o => MetricFlow.kernelFlowFrom (R o).flow (z o).time (z o).point inter_subset_left
      (fun _ hs => hs.2.le)) (fun o => (R o).flow.regularPartHeatKernel (z o)) J hμ
    (fun o => isChartDensityBefore_regularPartHeatKernel (hI o) (hl o) (z o))
  let S := {q : ℝ × K.lim.Carrier | q.1 ∈ interior K.lim.times ∧ q.1 < c}
  have hS : IsOpen S := (isOpen_interior.preimage continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)
  apply CInfLocConvergesOn.congr_eventually hS
    (H.mono (show S ⊆ _ from fun q hq => ⟨hq.1, hq.2.trans hc⟩)) _ (fun _ _ => rfl)
  intro D hD _
  refine ⟨S, hS, hD, ?_⟩
  have hlate : ∀ᶠ i in atTop, c < ((xs i).time : ℝ) := hT.eventually (Ioi_mem_nhds hc)
  filter_upwards [P.original_window_source_two_point_kernel hbh htimes σ hσ K,
    K.eventually_embedding, hlate] with i hi he ht q hq
  have hq' := he.1 (interior_subset hq.1)
  simp only [SmoothConvergence.pullFun, dite_eq_left hq']
  exact (hi (xs i) q.1 hq.1 (hq.2.trans ht) hq' (K.toCarrier i q.2)).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
