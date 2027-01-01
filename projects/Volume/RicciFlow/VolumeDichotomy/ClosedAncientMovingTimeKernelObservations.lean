/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingTimeKernelObservations
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatEvolution
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleKernel

/-! # Compact observations of the actual two-point kernel with moving pole times -/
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

local notation "physicalRows[" P "," σ "]" =>
  (fun o : Option ℕ => ClosedNoncollapsedLimitPresentation.originalOpenPairs P (Option.map σ o))
local notation "physicalMaps[" P "," σ "]" =>
  Correspondence.reindex (ClosedNoncollapsedLimitPresentation.originalOpenComparison P)
    (Option.map σ)

/-- On the prescribed ancient comparisons, retain the actual space and time of every pole.
Every weighted kernel profile continuous at the limiting pole time converges on compact sets. -/
theorem original_strict_past_kernel_observations_on_prescribed_comparison
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
    (θ : ℕ → ℕ) (hθ : StrictMono θ) (s : ℝ) (hs : s ∈ interior K.lim.times)
    (w : K.lim.Carrier)
    (c : RegularSliceComparison (K.lim.metric s) w (fun i => P.metric i s) (P.sliceKernel s)
      (fun B =>
        let τ : (physicalRows[P,σ] none).times := ⟨s, K.lim.times_subset (interior_subset hs)⟩
        let μ : Measure ((physicalRows[P,σ] none).flow.Slice τ) :=
          (physicalRows[P,σ] none).conjugate.probability τ
        μ.real (K.lim.slice ⟨s, interior_subset hs⟩ '' B)))
    (hseq : c.seq = σ ∘ θ)
    (hem : ∀ i, ∃ hi : s ∈ (K.chart (θ i)).times, ∀ y : c.domain,
      c.embed i y = ((K.chart (θ i)).slice ⟨s, hi⟩ (K.toCarrier (θ i) y.val)).val)
    (x : (physicalRows[P,σ] none).flow.SpaceTime)
    (xs : ∀ i, (physicalRows[P,σ] (some i)).flow.SpaceTime) (J : Set ℝ)
    (hx : (physicalMaps[P,σ]).PointConvergesWithin
      (fun o => (SmoothConvergence.extend (P := physicalRows[P,σ]) x xs o).time)
      (fun o => (SmoothConvergence.extend (P := physicalRows[P,σ]) x xs o).point) J)
    (hst : s < (x.time : ℝ))
    (G : ℝ → ℝ → ℝ) (wgt : ℝ × ℝ → ℝ) (hol : ∀ z, ContinuousAt wgt ((x.time : ℝ), z))
    (hslices : ∀ T, s < T → Continuous (fun z => wgt (T, z)))
    (law : ∀ T, s < T → ∀ z : ℝ, 0 ≤ z → wgt (T, z) = z * G T z)
    (D : Set c.domain) (hD : IsCompact D) :
    let H (i : ℕ) : KernelFunction N := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let T (i : ℕ) : ℝ := (xs (θ i)).time
    let z (i : ℕ) : N := (xs (θ i)).point.val
    let k (y : c.domain) := (physicalRows[P,σ] none).flow.regularPartHeatKernel x
      (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩))
    Tendsto (fun i => ∫ y in c.embed i '' D, G (T i) (H (c.seq i) (z i) (T i) y s)
      ∂conjugateKernelMeasure (P.metric (c.seq i)) (H (c.seq i)) (T i) (z i) s) atTop
      (𝓝 (∫ y in D, wgt (x.time, k y) ∂regularChartOpenVolume K.lim s c.domain)) := by
  intro H
  let R := physicalRows[P,σ]
  let C := physicalMaps[P,σ]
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
  have cont : ∀ᶠ i in atTop, Continuous (density i) ∧ ∀ y, 0 ≤ density i y := by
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
    exact ⟨(hevo.smooth.contMDiff_spatial le_rfl hi le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id), fun y => (hevo.positive s (T i) le_rfl hi le_rfl
        (z i) y).le⟩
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
  exact closedKernel_observation_on_moving_compact_chart (fun i => P.metric (c.seq i))
    (fun i => H (c.seq i)) hst T (ht.1.comp hθ.tendsto_atTop) z c.embed c.localDiffeo
    c.injective _ c.metric (fun y => v y.val) cont conv G wgt hol hslices law hD

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
