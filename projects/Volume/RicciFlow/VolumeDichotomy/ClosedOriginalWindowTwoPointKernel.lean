/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedActualSliceTransitionDensity
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWindow
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # The genuine two-point heat kernel on two original comparison members -/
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

/-- Every later pole in the restricted source row has its actual ordinary
two-point kernel as chart density on the earlier regular member. All poles and
earlier interior times use the same row threshold and chart maps. -/
theorem original_window_source_two_point_kernel {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R i := restrictFamily P.poleRows (Ioo a b) (some (σ i))
    ∀ᶠ i in atTop, ∀ (z : (R i).flow.SpaceTime) (t : ℝ), t ∈ interior K.lim.times →
      t < z.time → ∀ (ht : t ∈ (K.chart i).times) (y : (K.chart i).Carrier),
      (R i).flow.regularPartHeatKernel z ((K.chart i).toSpaceTime (y, ⟨t, ht⟩)) =
        heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
          (P.ricciFlow (σ i)).locallySmooth z.point.val z.time
            ((K.chart i).slice ⟨t, ht⟩ y).val t := by
  intro R
  have depth := (tendsto_natCast_atTop_atTop.comp (P.depth_tendsto.comp hσ.tendsto_atTop) :
    Tendsto (fun i => (P.depth (σ i) : ℝ)) atTop atTop)
  filter_upwards [K.eventually_embedding, depth.eventually (eventually_gt_atTop (-a))]
    with i hi hdeep z t ht hz ht' y
  change -a < (P.depth (σ i) : ℝ) at hdeep
  let T := R i
  have hI : T.times.OrdConnected := (htimes _).symm ▸ ordConnected_Ioo
  have earlier (q : ℝ) (hq : q ∈ T.times) : ∃ s ∈ T.times, s < q := by
    have hw : q ∈ Ioo a b := (htimes _).le hq
    obtain ⟨s, has, hsq⟩ := exists_between hw.1
    exact ⟨s, (htimes _).ge ⟨has, hsq.trans hw.2⟩, hsq⟩
  have ho : IsOpen T.times := (htimes _).symm ▸ isOpen_Ioo
  have hl (s : T.times) : IsLeftAccumulationTime T.times s :=
    isLeftAccumulationTime_of_leftOpen hI earlier s.2
  let ψ := K.chart i
  let φ := ψ.liftTimeRestrictionOfLeftAccumulation
    (F := (P.poleRows (some (σ i))).flow)
    (hJI := show T.times ⊆ (P.poleRows (some (σ i))).times from inter_subset_right)
    (ho.preimage continuous_subtype_val) hl
  have hw : t ∈ Ioo a b := (htimes none).le (K.lim.times_subset (interior_subset ht))
  have hO : t ∈ ψ.openTimes :=
    ⟨ht', mem_nhdsWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp ht) hi.1)⟩
  have hτ := ψ.mem_kernelTimes_of_mem_nhdsWithin hI hO.2 (ψ.times_subset ht') z.time.2 hz
  have hrepr := ψ.comap_kernel_eq_withDensity_kernelDensity z hτ
  refine (regularPartHeatKernel_toSpaceTime_eq hI earlier ψ z hO hz y).trans ?_
  exact closedActualSliceChart_transition_density_eq hh (P.depth (σ i)) (P.metric (σ i))
    (P.ricciFlow (σ i)) (P.pole (σ i)) φ ⟨t, ht'⟩ (hw.2.trans_le hbh)
    ⟨z.time, inter_subset_right z.time.2⟩ hz z.point
    (by change -((P.depth (σ i) : ℝ) + 1) < t; linarith only [hdeep, hw.1])
    (ψ.continuous_kernelDensity z hτ) (ψ.kernelDensity_nonneg z hτ) hrepr y

/-- The common atlas comparison of its two regular heat kernels is a comparison
of the ordinary closed kernels at both actual embedded points. This gives
pointwise convergence between possibly different members at distinct times. -/
theorem original_window_actual_two_point_kernel_converges {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K₁ K₂ : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (hpair : HeatKernelPairTendsto K₁ K₂)
    (x : K₁.lim.Carrier) (y : K₂.lim.Carrier) {s t : ℝ} (hts : t < s)
    (hs : s ∈ K₁.lim.times) (ht : t ∈ interior K₂.lim.times) :
    let T := restrictFamily P.poleRows (Ioo a b) none
    let k := T.flow.regularPartHeatKernel (K₁.lim.toSpaceTime (x, ⟨s, hs⟩))
      (K₂.lim.toSpaceTime (y, ⟨t, interior_subset ht⟩))
    ∀ η > 0, ∀ᶠ i in atTop, ∃ hs' : s ∈ (K₁.chart i).times, ∃ ht' : t ∈ (K₂.chart i).times,
      |heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
        (P.ricciFlow (σ i)).locallySmooth
        ((K₁.chart i).slice ⟨s, hs'⟩ (K₁.toCarrier i x)).val s
        ((K₂.chart i).slice ⟨t, ht'⟩ (K₂.toCarrier i y)).val t - k| < η := by
  intro T k η hη
  filter_upwards [K₁.eventually_embedding, K₂.eventually_embedding,
    P.original_window_source_two_point_kernel hbh htimes σ hσ K₂,
    hpair x y s t hs (interior_subset ht) hts η hη] with i h₁ h₂ hh' hclose
  let hs' := h₁.1 hs
  let ht' := h₂.1 (interior_subset ht)
  refine ⟨hs', ht', ?_⟩
  have H := hclose hs' ht'
  have eq := hh' ((K₁.chart i).toSpaceTime (K₁.toCarrier i x, ⟨s, hs'⟩)) t ht hts ht'
    (K₂.toCarrier i y)
  exact lt_of_eq_of_lt (congrArg (fun z : ℝ => |z - k|) eq.symm) H

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
