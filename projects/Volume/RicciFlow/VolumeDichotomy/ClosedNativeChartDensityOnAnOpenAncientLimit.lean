/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientChartMass

/-! # Native strict-past charts when the terminal time is absent -/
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

theorem actual_open_times_of_strict_past (past : Iio h ⊆ Q.times) (o : Option ℕ) :
    (P.originalOpenPairs o).times = P.originalOpenTimes o := by
  apply inter_eq_left.mpr
  cases o with
  | none => exact past
  | some i => exact Ioo_subset_Icc_self

/-- All strict-past times of the limit belong to one native convergence
setting, with precisely the original convergent row sequence. -/
theorem native_chart_setting_of_strict_past (past : Iio h ⊆ Q.times)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E))) :
    Setting P.originalOpenPairs P.originalOpenComparison ∅ (bamlerHn (Module.finrank ℝ E)) := by
  constructor
  · intro o
    cases o with
    | none => exact ordConnected_Iio
    | some _ => exact ordConnected_Ioo
  · intro o
    exact (P.actual_open_times_of_strict_past past o).ge
  · intro i
    apply IsIntrinsic.isAlmostAlwaysIntrinsic
    intro t
    exact closedPoleHeatPair_intrinsic hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
      ⟨t, t.2.2⟩
  · intro o
    apply IsHConcentrated.restrict _ _ inter_subset_right
    cases o with
    | none => exact hH
    | some i => exact (P.row_concentrated_singleton i).1
  · rintro (_ | i) t ht
    · exact ⟨t - 1, by change t - 1 < h; change t < h at ht; linarith, by linarith⟩
    · obtain ⟨s, h₁, h₂⟩ := exists_between ht.1
      exact ⟨s, ⟨h₁, h₂.trans ht.2⟩, h₂⟩
  · rfl
  · apply originalVaryingRows_converge _ _ _ _ P.converges
    intro a b hab
    have hd : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp P.depth_tendsto
    filter_upwards [hd.eventually (eventually_gt_atTop (-a))] with i hi
    intro t ht
    change -((P.depth i : ℝ) + 1) < t ∧ t < h
    exact ⟨by linarith [ht.1], hab ht⟩
  · intro t ht
    obtain ⟨s, hs, sh⟩ := exists_between (show t < h from ht.1)
    exact (hs.not_ge (ht.2 sh)).elim

theorem no_greatest_actual_open_time (past : Iio h ⊆ Q.times) (o : Option ℕ) (t : ℝ) :
    ¬ IsGreatest (P.originalOpenPairs o).times t := by
  rw [P.actual_open_times_of_strict_past past]
  rintro ht
  cases o with
  | none =>
    obtain ⟨s, hts, sh⟩ := exists_between (show t < h from ht.1)
    exact hts.not_ge (ht.2 sh)
  | some i =>
    obtain ⟨s, hts, sh⟩ := exists_between ht.1.2
    exact hts.not_ge (ht.2 ⟨ht.1.1.trans hts, sh⟩)

open Classical in
/-- All spacetime derivatives of the original closed densities converge
on each member of the common ancient atlas. -/
theorem native_density_smooth_convergence_of_strict_past (past : Iio h ⊆ Q.times)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let hI (o : Option ℕ) :=
      (P.native_chart_setting_of_strict_past past hH).ordConnected_times (o.map σ)
    CInfLocConvergesOn (n := K.lim.dim) {z | z.1 ∈ interior K.lim.times}
      (fun i (z : ℝ × K.lim.Carrier) =>
      if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
        (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0)
      (pullFun K.lim id (nonterminalDensity (hI none) (R none).conjugate)) := by
  classical
  intro R hI
  let v (o : Option ℕ) := nonterminalDensity (hI o) (R o).conjugate
  have setting := (P.native_chart_setting_of_strict_past past hH).comp_strictMono hσ
  have native := ConvergenceChart.density_tendsto_interior setting K v
    (fun o => isChartDensity_nonterminalDensity (hI o) (R o).conjugate
      (P.no_greatest_actual_open_time past (o.map σ)))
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
theorem native_density_local_convergence_of_strict_past (past : Iio h ⊆ Q.times)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let hI (o : Option ℕ) :=
      (P.native_chart_setting_of_strict_past past hH).ordConnected_times (o.map σ)
    TendstoLocallyUniformlyOn (fun i (z : ℝ × K.lim.Carrier) =>
      if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
        (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0)
      (pullFun K.lim id (nonterminalDensity (hI none) (R none).conjugate)) atTop
      {z | z.1 ∈ interior K.lim.times} :=
  (P.native_density_smooth_convergence_of_strict_past past hH σ hσ K).1


end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
