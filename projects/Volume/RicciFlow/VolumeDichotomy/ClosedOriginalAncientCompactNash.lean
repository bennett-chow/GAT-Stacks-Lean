/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingKernelCompactEntropy
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowHeatEvolution
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleKernel

/-! # Compact Nash potential on the actual ancient comparison maps -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On a fixed earlier compact, the signed potential of an actual moving
closed pole converges on the prescribed spatial maps. The later times agree
with the limit pole time on a tail. No positivity of the limiting density
is required. -/
theorem original_strict_past_nash_potential_on_prescribed_comparison (full : Q.times = Iic h)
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
          s < (x.time : ℝ) → (∀ᶠ i in atTop, ((xs (θ i)).time : ℝ) = x.time) →
            ∀ D : Set c.domain, IsCompact D →
            let v (y : c.domain) := (R none).flow.regularPartHeatKernel x
              (K.lim.toSpaceTime (y.val, ⟨s, interior_subset hs⟩))
            let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((x.time : ℝ) - s))
            Tendsto (fun i => ∫ y in c.embed i '' D,
              kernelPotential (P.metric (c.seq i)) (H (c.seq i)) s x.time (xs (θ i)).point.val y
                ∂conjugateKernelMeasure (P.metric (c.seq i)) (H (c.seq i))
                  x.time (xs (θ i)).point.val s) atTop
              (𝓝 (∫ y in D, Real.negMulLog (v y) - A * v y
                ∂regularChartOpenVolume K.lim s c.domain)) := by
  intro R C H θ hθ s hs w τ μ c hseq hem x xs J hx hst htime D hD v A
  let : SigmaCompactSpace c.domain := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (𝓡 K.lim.dim) c.domain.isOpen)
  have hk := (P.original_strict_past_actual_kernel_smooth_before_moving_pole full hH σ hσ K
    x xs J hx).1
  have hlocal := tendstoLocallyUniformlyOn_univ.mp (hk.comp (fun y : c.domain => (s, y.val))
    (fun _ _ => ⟨hs, hst⟩) (continuous_const.prodMk continuous_subtype_val).continuousOn)
  let z (i : ℕ) := (xs (θ i)).point.val
  apply closedKernel_potential_on_moving_compact_chart (fun i => P.metric (c.seq i))
    (fun i => H (c.seq i)) hst z c.embed c.localDiffeo c.injective _
    c.metric v _ _ hD
  · filter_upwards [htime] with i ht
    obtain ⟨hold, _⟩ := hem i
    have hsrow : s ∈ (closedPoleSlab (P.depth (c.seq i)) h hh).carrier := by
      rw [hseq]
      exact ((K.chart (θ i)).times_subset hold).2
    have htrow : (x.time : ℝ) ∈ (closedPoleSlab (P.depth (c.seq i)) h hh).carrier := by
      rw [← ht, hseq]
      exact (xs (θ i)).time.2.2
    have hevo := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
      (P.metric (c.seq i)) ordConnected_Icc (P.ricciFlow (c.seq i)).locallySmooth
      s hsrow x.time htrow hst.le
    exact ⟨(hevo.smooth.contMDiff_spatial le_rfl hst le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id), fun y =>
        (hevo.positive s x.time le_rfl hst le_rfl (z i) y).le⟩
  · intro U hU y
    obtain ⟨B, hB, he⟩ := hlocal U hU y
    refine ⟨B, hB, ?_⟩
    filter_upwards [hθ.tendsto_atTop.eventually he, htime] with i hi ht y' hy
    obtain ⟨htime, hemb⟩ := hem i
    simpa only [Function.comp_apply, SmoothConvergence.pullFun, dite_eq_left htime,
      dite_eq_left (interior_subset hs), id_eq, RegularChart.toSpaceTime_point,
      RegularChart.toSpaceTime_time, v, z, H, hseq, hemb, ht] using hi y' hy

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
