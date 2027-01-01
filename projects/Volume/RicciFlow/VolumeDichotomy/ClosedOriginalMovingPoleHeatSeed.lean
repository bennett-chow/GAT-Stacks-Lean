/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatSeedFromCompactMass
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientMovingPoleMass

/-! # Heat propagation of compact seeds from moving poles on the original strict-past charts -/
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

/-- On the original rows, transport the same signed initial function by zero
extension through each prescribed embedding. Its heat value at a convergent
moving pole tends to the actual heat value of the extended limiting function. -/
theorem original_strict_past_heat_of_compact_seed_on_prescribed_comparison (full : Q.times = Iic h)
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
          ∀ hst : s < (x.time : ℝ), ∀ f : c.domain → ℝ, Continuous f → HasCompactSupport f →
            Tendsto (fun i => ∫ y, (c.embed i).extend f 0 y ∂conjugateKernelMeasure
              (P.metric (c.seq i)) (H (c.seq i)) (xs (θ i)).time (xs (θ i)).point.val s) atTop
              (𝓝 (∫ z, (K.lim.slice ⟨s, interior_subset hs⟩ ∘ Subtype.val).extend f 0 z
                ∂(R none).flow.kernel τ x.time hst.le x.point)) := by
  intro R C H θ hθ s hs w τ μ c hseq hem x xs J hx hst f hf compact
  let : BorelSpace N := ⟨rfl⟩
  let : BorelSpace K.lim.Carrier := ⟨rfl⟩
  let : MeasurableSpace c.domain := borel c.domain
  let : BorelSpace c.domain := ⟨rfl⟩
  let e := K.lim.slice ⟨s, interior_subset hs⟩ ∘ (Subtype.val : c.domain → K.lim.Carrier)
  have he : MeasurableEmbedding e :=
    (K.lim.measurableEmbedding_slice_of_sigmaCompact (interior_subset hs)).comp
      c.domain.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  let ν i := conjugateKernelMeasure (P.metric (c.seq i)) (H (c.seq i))
    (xs (θ i)).time (xs (θ i)).point.val s
  have before := (C.pointConvergesWithin_iff _ _ _).mp hx
  have prob : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i) := by
    filter_upwards [hθ.tendsto_atTop.eventually (before.1.eventually (Ioi_mem_nhds hst))]
      with i hi
    obtain ⟨htime, _⟩ := hem i
    have hsrow : s ∈ (closedPoleSlab (P.depth (c.seq i)) h hh).carrier := by
      rw [hseq]
      exact ((K.chart (θ i)).times_subset htime).2
    have htrow : ((xs (θ i)).time : ℝ) ∈ (closedPoleSlab (P.depth (c.seq i)) h hh).carrier := by
      rw [hseq]
      exact (xs (θ i)).time.2.2
    have evo := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
      (P.metric (c.seq i)) ordConnected_Icc (P.ricciFlow (c.seq i)).locallySmooth
      s hsrow (xs (θ i)).time htrow hi.le
    exact evo.isProbabilityMeasure_conjugate le_rfl hi.le le_rfl (xs (θ i)).point.val
  apply closedKernel_extended_seed_integral_of_compact_mass c.embed e (fun i =>
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (c.localDiffeo i).contMDiff.continuous (c.injective i)
      (c.localDiffeo i).isOpenMap).measurableEmbedding) he ν _ prob _ f hf compact
  intro S hS
  simpa only [e, image_comp] using
    P.original_strict_past_moving_kernel_mass_on_prescribed_comparison full hH σ hσ K θ hθ
      s hs w c hseq hem x xs J hx hst S hS

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
