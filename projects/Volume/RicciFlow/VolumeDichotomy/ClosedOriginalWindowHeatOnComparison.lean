/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatEvolution

/-! # Propagation on an independently prescribed original comparison -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Propagate a compact signed test using any given comparison on a strict
subsequence of the original chart. The earlier embedding, row index and
later pole are prescribed, so this applies simultaneously with another
chart comparison on the same rows. -/
theorem original_window_heat_test_on_prescribed_comparison {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) :
    let R (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    let C := (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
      (Option.map σ)
    let H i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ s (hs : s ∈ interior K.lim.times) (w : K.lim.Carrier),
      let τ : (R none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
      let μ := ((R none).conjugate.probability τ : Measure ((R none).flow.Slice τ))
      ∀ c : RegularSliceComparison (K.lim.metric s) w (fun i => P.metric i s)
          (P.sliceKernel s) (fun B => μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)),
        c.seq = σ ∘ θ →
        (∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
          c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val) →
        ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (J : Set ℝ),
          C.PointConvergesWithin (fun o => (extend x xs o).time)
            (fun o => (extend x xs o).point) J →
          s < (x.time : ℝ) → ∀ (ψ : ℕ → c.domain → ℝ) (v : c.domain → ℝ) (D : Set c.domain),
          IsCompact D → (∀ᶠ i in atTop, Continuous (ψ i)) → TendstoLocallyUniformly ψ v atTop →
          (∀ᶠ i in atTop, ∀ y ∉ D, ψ i y = 0) →
          Tendsto (fun i => kernelEvolution (P.metric (c.seq i)) (H (c.seq i)) s
            ((c.embed i).extend (ψ i) 0) (xs (θ i)).time (xs (θ i)).point.val) atTop
            (𝓝 (∫ y in D, (R none).flow.regularPartHeatKernel x
              (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩)) * v y
                ∂regularChartOpenVolume K.lim s c.domain)) := by
  intro R C H θ hθ s hs w τ μ c hseq hem x xs J hx hst ψ v D hD hψ hψv hsupp
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  obtain ⟨b', hsb, hbx⟩ := exists_between hst
  have hk := (P.original_window_actual_kernel_smooth_before_moving_pole hbh htimes σ hσ K
    x xs J hx b' hbx).1
  have hlocal := tendstoLocallyUniformlyOn_univ.mp (hk.comp (fun y : c.domain => (s, y.val))
    (fun _ _ => ⟨hs, hsb⟩) (continuous_const.prodMk continuous_subtype_val).continuousOn)
  let T (i : ℕ) := ((xs (θ i)).time : ℝ)
  let z (i : ℕ) := (xs (θ i)).point.val
  have ht := (C.pointConvergesWithin_iff _ _ _).mp hx
  have hlate : ∀ᶠ i in atTop, s < T i :=
    hθ.tendsto_atTop.eventually (ht.1.eventually (Ioi_mem_nhds hst))
  apply closedLine_moving_pole_compact_seed (fun i => P.metric (c.seq i))
    (fun i => H (c.seq i)) s T z hlate c.embed c.localDiffeo c.injective _
    c.metric ψ v _ hψ hψv _ _ hD hsupp
  · filter_upwards [hlate] with i hi
    obtain ⟨htime, _⟩ := hem i
    have hsrow : s ∈ (closedPoleSlab (P.depth (c.seq i)) h hh).carrier := by
      rw [hseq]
      exact ((K.chart (θ i)).times_subset htime).2
    have htrow : T i ∈ (closedPoleSlab (P.depth (c.seq i)) h hh).carrier := by
      rw [hseq]
      exact (xs (θ i)).time.2.2
    have hevo := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
      (P.metric (c.seq i)) ordConnected_Icc (P.ricciFlow (c.seq i)).locallySmooth
      s hsrow (T i) htrow hi.le
    exact ((hevo.smooth.contMDiff_spatial le_rfl hi le_rfl).continuous.comp
      (continuous_const.prodMk (c.localDiffeo i).contMDiff.continuous))
  · intro U hU y
    obtain ⟨B, hB, he⟩ := hlocal U hU y
    refine ⟨B, hB, ?_⟩
    filter_upwards [hθ.tendsto_atTop.eventually he] with i hi y' hy
    obtain ⟨htime, hemb⟩ := hem i
    simpa only [Function.comp_apply, SmoothConvergence.pullFun, dite_eq_left htime,
      dite_eq_left (interior_subset hs), id_eq, RegularChart.toSpaceTime_point,
      RegularChart.toSpaceTime_time, T, z, H, hseq, hemb] using hi y' hy

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
