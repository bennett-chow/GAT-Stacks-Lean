/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceChartDensity
import RicciFlow.VolumeDichotomy.RegularSliceCompactMass
import RicciFlow.VolumeDichotomy.TangentCommonTime
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWindow
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity

/-! # The original closed kernel density on every member of the common window atlas

The restrictions of the distinguished conjugate flows converge on the given
correspondence. Their smooth chart densities equal the genuine source heat
kernels on the physical closed manifold at each strict interior stage point.
Thus one gets locally uniform convergence in time as well as in space on the
same maps that compare the source and target metrics.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair DifferentialGeometry
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The open window has no terminal slice. Every distinguished-density
comparison can be taken along the prescribed atlas subsequence. -/
theorem original_window_distinguished_density_converges {a b : ℝ}
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    let hI (o : Option ℕ) : (R o).times.OrdConnected := (htimes _).symm ▸ ordConnected_Ioo
    let v (o : Option ℕ) := nonterminalDensity (hI o) (R o).conjugate
    CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
      (fun i => pullFun (K.chart i) (K.toCarrier i) (v (some i))) (pullFun K.lim id (v none)) := by
  classical
  intro R hI v
  have hconv := originalPairWindow_converges (P := P.poleRows) (C := P.comparison)
    P.converges (Ioo a b)
  rw [empty_inter] at hconv
  have hsub := tangent_convergesWithinOnCompacts_comp_strictMono hconv hσ
  have hc := hsub.conjugateFlowConvergesWithinOnCompacts
  refine CInfLocConvergesOn.of_forall_lt isOpen_interior fun t₀ ht₀ =>
    K.conjugateTendsto_self (fun _ => t₀) tendsto_const_nhds
      (fun o => (R o).conjugate.restrict (R o).flow inter_subset_left) v ∅
      (conjugateFlowConvergesWithinOnCompacts_truncate hc t₀) ?_
  intro o
  apply isChartDensityBefore_nonterminalDensity
  intro t ht
  exact ht.2 ((htimes _).ge ((htimes none).le (K.lim.times_subset (interior_subset ht₀))))

open Classical in
/-- On the entire interior of this member, the actual source kernels,
evaluated at the physical stage points, converge locally uniformly in
spacetime to the distinguished density of the original restricted pair. -/
theorem original_window_actual_density_converges {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    let hI (o : Option ℕ) : (R o).times.OrdConnected := (htimes _).symm ▸ ordConnected_Ioo
    TendstoLocallyUniformlyOn (fun i (z : ℝ × K.lim.Carrier) =>
      if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
        (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0)
      (pullFun K.lim id (nonterminalDensity (hI none) (R none).conjugate)) atTop
      {z | z.1 ∈ interior K.lim.times} := by
  classical
  intro R hI
  have hnative := (P.original_window_distinguished_density_converges htimes σ hσ K).1
  have hdepth : Tendsto (fun i => (P.depth (σ i) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop)
  apply hnative.congr_inseparable
  filter_upwards [K.eventually_embedding, hdepth.eventually (eventually_gt_atTop (-a))]
    with i he hdeep z hz
  have ht : z.1 ∈ interior K.lim.times := hz
  have hw : z.1 ∈ Ioo a b := (htimes none).le (K.lim.times_subset (interior_subset ht))
  have hs : z.1 ∈ (K.chart i).times := he.1 (interior_subset ht)
  have ho : z.1 ∈ (K.chart i).openTimes :=
    ⟨hs, mem_nhdsWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp ht) he.1)⟩
  let T := R (some i)
  have hop : IsOpen T.times := (htimes _).symm ▸ isOpen_Ioo
  have hl (s : T.times) : IsLeftAccumulationTime T.times s := by
    have hin : (s : ℝ) ∈ Ioo a b := (htimes _).le s.2
    exact isLeftAccumulationTime_of_Ioo_subset hin.1 (fun q hq =>
      (htimes _).ge ⟨hq.1, hq.2.trans hin.2⟩)
  let φ := (K.chart i).liftTimeRestrictionOfLeftAccumulation
    (F := (P.poleRows (some (σ i))).flow)
    (hJI := show T.times ⊆ (P.poleRows (some (σ i))).times from inter_subset_right)
    (hop.preimage continuous_subtype_val) hl
  have hmax : ¬ IsGreatest T.times z.1 := by
    obtain ⟨s, hts, hsb⟩ := exists_between hw.2
    exact fun H => hts.not_ge (H.2 ((htimes _).ge ⟨hw.1.trans hts, hsb⟩))
  have htop := hw.2.trans_le hbh
  apply Inseparable.of_eq
  simp only [SmoothConvergence.pullFun, dite_eq_left hs]
  apply closedActualSliceChart_density_eq hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨z.1, hs⟩ htop
    (by change -((P.depth (σ i) : ℝ) + 1) < z.1; linarith only [hdeep, hw.1])
    (continuous_nonterminalDensity (hI (some i)) T.conjugate (K.chart i) ho hmax)
    (fun y => nonterminalDensity_nonneg (hI (some i)) T.conjugate _)
    (comap_eq_withDensity_nonterminalDensity (hI (some i)) T.conjugate (K.chart i) ho hmax)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
