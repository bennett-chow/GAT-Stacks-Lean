/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlas
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowChartDensity
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDerived
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization

/-! # The actual distinguished kernels on the strict-past atlas

The support embedding of the restricted chart is the physical source map.
Lifting it to the original closed heat pair identifies its smooth density
on every strict-past slice. This uses no extra extraction of kernel rows.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow DifferentialGeometry
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Topology NNReal Manifold ContDiff
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

theorem originalOpenPairs_no_greatest (full : Q.times = Iic h) (o : Option ℕ) (t : ℝ) :
    ¬ IsGreatest (P.originalOpenPairs o).times t := by
  rw [P.originalOpenPairs_times full]
  rintro ht
  cases o with
  | none =>
    obtain ⟨s, hts, sh⟩ := exists_between (show t < h from ht.1)
    exact hts.not_ge (ht.2 sh)
  | some i =>
    obtain ⟨s, hts, sh⟩ := exists_between ht.1.2
    exact hts.not_ge (ht.2 ⟨ht.1.1.trans hts, sh⟩)

/-- A regular chart on the open physical row lifts to the actual closed
pole pair with identical spatial map, time interval and chart metric. -/
def liftOriginalOpenSourceChart (i : ℕ) (c : (P.originalOpenPairs (some i)).flow.RegularChart) :
    (P.poleRows (some i)).flow.RegularChart := by
  let T := P.originalOpenPairs (some i)
  have times : T.times = Ioo (-((P.depth i : ℝ) + 1)) h :=
    inter_eq_left.mpr Ioo_subset_Icc_self
  have hop : IsOpen T.times := times.symm ▸ isOpen_Ioo
  apply c.liftTimeRestrictionOfLeftAccumulation (F := (P.poleRows (some i)).flow)
    (hJI := show T.times ⊆ (P.poleRows (some i)).times from inter_subset_right)
    (hop.preimage continuous_subtype_val)
  intro t
  have ht := times.le t.2
  exact isLeftAccumulationTime_of_Ioo_subset ht.1 (fun q hq => times.ge ⟨hq.1, hq.2.trans ht.2⟩)

/-- In a regular chart of an individual open original row, its distinguished
density on any interior slice is the actual physical kernel at that slice. -/
theorem original_open_row_chart_kernel_density (i : ℕ)
    (φ : (P.originalOpenPairs (some i)).flow.RegularChart) {t : ℝ}
    (ht : t ∈ φ.openTimes) (y : φ.Carrier) :
    let R := P.originalOpenPairs (some i)
    let times : R.times = Ioo (-((P.depth i : ℝ) + 1)) h := inter_eq_left.mpr Ioo_subset_Icc_self
    let hI : R.times.OrdConnected := times.symm ▸ ordConnected_Ioo
    nonterminalDensity hI R.conjugate (φ.toSpaceTime (y,⟨t,ht.1⟩)) =
      P.sliceKernelDensity t i (φ.slice ⟨t,ht.1⟩ y).val := by
  intro R times hI
  have inTime := φ.times_subset ht.1
  have hn : ¬ IsGreatest R.times t := by
    intro hm
    obtain ⟨q,htq,hqh⟩ := exists_between inTime.1.2
    exact htq.not_ge (hm.2 ⟨⟨inTime.1.1.trans htq,hqh⟩,inTime.2.1.trans htq.le,hqh.le⟩)
  let ψ := P.liftOriginalOpenSourceChart i φ
  exact closedActualSliceChart_density_eq hh (P.depth i) (P.metric i)
    (P.ricciFlow i) (P.pole i) ψ ⟨t,ht.1⟩ inTime.1.2 inTime.1.1
    (continuous_nonterminalDensity hI R.conjugate φ ht hn)
    (fun _ => nonterminalDensity_nonneg hI R.conjugate _)
    (comap_eq_withDensity_nonterminalDensity hI R.conjugate φ ht hn) y

open Classical in
/-- All spacetime derivatives of the original closed densities converge
on each member of the common ancient atlas. -/
theorem original_strict_past_actual_density_smooth_converges (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let hI (o : Option ℕ) := (P.original_strict_past_setting full hH).ordConnected_times (o.map σ)
    CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
      (fun i (z : ℝ × K.lim.Carrier) =>
      if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
        (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0)
      (pullFun K.lim id (nonterminalDensity (hI none) (R none).conjugate)) := by
  classical
  intro R hI
  let v (o : Option ℕ) := nonterminalDensity (hI o) (R o).conjugate
  have setting := (P.original_strict_past_setting full hH).comp_strictMono hσ
  have native := ConvergenceChart.density_tendsto_interior setting K v
    (fun o => isChartDensity_nonterminalDensity (hI o) (R o).conjugate
      (P.originalOpenPairs_no_greatest full (o.map σ)))
  let : LocallyCompactSpace K.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  let S := {z : ℝ × K.lim.Carrier | z.1 ∈ interior K.lim.times}
  have hS : IsOpen S := isOpen_interior.preimage continuous_fst
  refine CInfLocConvergesOn.congr_eventually hS native ?_ (fun _ _ => rfl)
  intro C hC _
  refine ⟨S,hS,hC,?_⟩
  filter_upwards [K.eventually_embedding] with i he z hz
  have ht : z.1 ∈ interior K.lim.times := hz
  have hs := he.1 (interior_subset ht)
  have ho : z.1 ∈ (K.chart i).openTimes :=
    ⟨hs, mem_nhdsWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp ht) he.1)⟩
  simp only [SmoothConvergence.pullFun, dite_eq_left hs]
  exact (P.original_open_row_chart_kernel_density (σ i) (K.chart i) ho (K.toCarrier i z.2)).symm

open Classical in
/-- Locally uniform comparison of the actual original densities on the
same spacetime maps used for smooth metric convergence. -/
theorem original_strict_past_actual_density_converges (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let hI (o : Option ℕ) := (P.original_strict_past_setting full hH).ordConnected_times (o.map σ)
    TendstoLocallyUniformlyOn (fun i (z : ℝ × K.lim.Carrier) =>
      if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
        (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0)
      (pullFun K.lim id (nonterminalDensity (hI none) (R none).conjugate)) atTop
      {z | z.1 ∈ interior K.lim.times} :=
  (P.original_strict_past_actual_density_smooth_converges full hH σ hσ K).1

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
