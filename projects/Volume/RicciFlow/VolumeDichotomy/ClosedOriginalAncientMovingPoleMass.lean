/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatEvolution
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleKernel

/-! # Compact masses of moving poles on the original strict-past charts -/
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

/-- Every compact in the prescribed comparison chart has convergent actual
transition mass for convergent moving poles. Even the pole times may vary.
The limiting measure is the transition row of the specified metric flow. -/
theorem original_strict_past_moving_kernel_mass_on_prescribed_comparison (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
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
          ∀ hst : s < (x.time : ℝ), ∀ D : Set c.domain, IsCompact D →
            Tendsto (fun i =>
              (conjugateKernelMeasure (P.metric (c.seq i)) (H (c.seq i))
                (xs (θ i)).time (xs (θ i)).point.val s).real (c.embed i '' D)) atTop
              (𝓝 (((R none).flow.kernel τ x.time hst.le x.point).real
                (K.lim.slice ⟨s, interior_subset hs⟩ '' (Subtype.val '' D)))) := by
  intro R C H θ hθ s hs w τ μ c hseq hem x xs J hx hst D hD
  let : BorelSpace K.lim.Carrier := ⟨rfl⟩
  let : MeasurableSpace c.domain := borel c.domain
  let : BorelSpace c.domain := ⟨rfl⟩
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  have hk := (P.original_strict_past_actual_kernel_smooth_before_moving_pole full hH σ hσ K
    x xs J hx).1
  have hlocal := tendstoLocallyUniformlyOn_univ.mp (hk.comp (fun y : c.domain => (s, y.val))
    (fun _ _ => ⟨hs, hst⟩) (continuous_const.prodMk continuous_subtype_val).continuousOn)
  let T (i : ℕ) := ((xs (θ i)).time : ℝ)
  let z (i : ℕ) := (xs (θ i)).point.val
  have ht := (C.pointConvergesWithin_iff _ _ _).mp hx
  have hlate : ∀ᶠ i in atTop, s < T i :=
    hθ.tendsto_atTop.eventually (ht.1.eventually (Ioi_mem_nhds hst))
  let density (i : ℕ) (y : N) := H (c.seq i) (z i) (T i) y s
  let v (y : K.lim.Carrier) := (R none).flow.regularPartHeatKernel x
    (K.lim.toSpaceTime (y, ⟨s, interior_subset hs⟩))
  have cont : ∀ᶠ i in atTop, Continuous (fun y => density i (c.embed i y)) := by
    filter_upwards [hlate] with i hi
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
  have conv : TendstoLocallyUniformly (fun i y => density i (c.embed i y))
      (fun y : c.domain => v y.val) atTop := by
    intro U hU y
    obtain ⟨B, hB, he⟩ := hlocal U hU y
    refine ⟨B, hB, ?_⟩
    filter_upwards [hθ.tendsto_atTop.eventually he] with i hi y' hy
    obtain ⟨htime, hemb⟩ := hem i
    simpa only [Function.comp_apply, SmoothConvergence.pullFun, dite_eq_left htime,
      dite_eq_left (interior_subset hs), id_eq, RegularChart.toSpaceTime_point,
      RegularChart.toSpaceTime_time, density, v, T, z, H, hseq, hemb] using hi y' hy
  let F := (R none).flow
  let ν := F.kernel τ x.time hst.le x.point
  let A := K.lim.slice ⟨s, interior_subset hs⟩
  have hA := K.lim.measurableEmbedding_slice_of_sigmaCompact (interior_subset hs)
  have hI := (P.original_strict_past_setting full hH).ordConnected_times none
  have hIl : ∀ t ∈ (R none).times, ∃ u ∈ (R none).times, u < t := by
    intro t ht
    refine ⟨t-1, (P.originalOpenPairs_times full none).ge ?_, by linarith⟩
    exact lt_trans (by linarith : t-1 < t) ht.1
  have hopen : s ∈ K.lim.openTimes := ⟨interior_subset hs,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hs)⟩
  have limit := comap_kernel_eq_withDensity_regularPartHeatKernel hI hIl K.lim x hopen hst
  let V i := (sliceVolume (P.metric (c.seq i)) s).withDensity
    (fun y => ENNReal.ofReal (density i y))
  let cmp := RegularSliceComparison.of_density (K.lim.metric s) w c.domain c.contains
    (fun i => P.metric (c.seq i) s) V id strictMono_id c.embed c.localDiffeo c.injective
    c.metric density (fun y : c.domain => v y.val) (fun _ => rfl) cont conv ν A
    (hA.comp c.domain.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding)
    (comap_chart_density_on_open (K.lim.metric s) c.domain ν hA (fun y => ENNReal.ofReal (v y))
      limit)
  apply (cmp.compactMass D hD).congr'
  filter_upwards [hlate] with i hi
  change (V i).real (c.embed i '' D) =
    (conjugateKernelMeasure (P.metric (c.seq i)) (H (c.seq i)) (T i) (z i) s).real (c.embed i '' D)
  exact congrArg (fun ν : Measure N => ν.real (c.embed i '' D))
    (conjugateKernelMeasure_of_lt (P.metric (c.seq i)) (H (c.seq i)) hi (z i)).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
