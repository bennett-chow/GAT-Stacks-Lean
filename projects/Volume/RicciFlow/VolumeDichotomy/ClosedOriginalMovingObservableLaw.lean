/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPotentialMomentsOnGivenRows
import RicciFlow.VolumeDichotomy.ClosedLawOnFullMassCharts
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelBandVariance

/-! # Bounded height observations on the actual transition measures -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal ENNReal BoundedContinuousFunction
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


/-- The earlier observable on a full-mass chart family has its physical weak
limit under every converging sequence of original later poles. No convergence
of an integral is required, and the poles may move in space and time. -/
theorem original_moving_pole_observable_law_on_full_atlas
    (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (physicalRows[P,σ]) (physicalMaps[P,σ]) ∅)
    (τ : (physicalRows[P,σ] none).times) (ht : ∀ j, τ.val ∈ interior (K j).lim.times)
    (x : (physicalRows[P,σ] none).flow.SpaceTime)
    (xs : ∀ i, (physicalRows[P,σ] (some i)).flow.SpaceTime) (J : Set ℝ)
    (hx : (physicalMaps[P,σ]).PointConvergesWithin
      (fun o => (extend (P := physicalRows[P,σ]) x xs o).time)
      (fun o => (extend (P := physicalRows[P,σ]) x xs o).point) J)
    (hst : τ.val < (x.time : ℝ)) :
    let S := physicalRows[P,σ] none
    let μ := S.flow.kernel τ x.time hst.le x.point
    let e (j : ι) : (K j).lim.Carrier → S.flow.Slice τ :=
      (K j).lim.slice ⟨τ.val, interior_subset (ht j)⟩
    let H i := heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
      (P.ricciFlow (σ i)).locallySmooth
    let ν i := conjugateKernelMeasure (P.metric (σ i)) (H i) (xs i).time (xs i).point.val τ.val
    μ (⋃ j, range (e j)) = 1 →
    ∀ (row : ∀ j, ℕ → (K j).lim.Carrier → N),
      (∀ j, ∀ᶠ i in atTop, ∃ h : τ.val ∈ ((K j).chart i).times, ∀ z,
        row j i z = (((K j).chart i).slice ⟨τ.val,h⟩ ((K j).toCarrier i z)).val) →
    ∀ (w : S.flow.Slice τ → ℝ) (f : ℕ → N → ℝ), (∀ j, Continuous (w ∘ e j)) →
      (∀ᶠ i in atTop, Continuous (f i)) →
      (∀ j, TendstoLocallyUniformly (fun i => f i ∘ row j i) (w ∘ e j) atTop) →
      AEMeasurable w μ ∧ ∀ ψ : ℝ →ᵇ ℝ, Tendsto (fun i => ∫ z, ψ (f i z) ∂ν i) atTop
        (𝓝 (∫ z, ψ (w z) ∂μ)) := by
  classical
  intro S μ e H ν cover row actual w f cont cf conv
  let : BorelSpace N := ⟨rfl⟩
  let μ' := S.flow.kernelProbability τ x.time hst.le x.point
  let : IsProbabilityMeasure μ := μ'.property
  have hacc : IsLeftAccumulationTime S.times τ.val :=
    isLeftAccumulationTime_of_Ioo_subset (a := τ.val - 1) (by linarith)
      (fun q hq => (P.originalOpenPairs_times full none).ge (hq.2.trans τ.property.1))
  have he j : Topology.IsOpenEmbedding (e j) :=
    (K j).lim.isOpenEmbedding_slice (interior_subset (ht j)) hacc
  have pr : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i) := by
    have age := ((physicalMaps[P,σ]).pointConvergesWithin_iff _ _ _).mp hx
    have band := P.original_band_kernel_potential_variance τ.property.1
    filter_upwards [hσ.tendsto_atTop.eventually band,
      age.1.eventually (Ioi_mem_nhds hst)] with i good before
    exact (good τ.val (xs i).time le_rfl before (xs i).time.2.2.2 (xs i).point.val).1
  let completed (i : ℕ) : Measure N :=
    if IsProbabilityMeasure (ν i) then ν i else Measure.dirac (P.pole (σ i))
  have normalized (i : ℕ) : IsProbabilityMeasure (completed i) := by
    by_cases hi : IsProbabilityMeasure (ν i)
    · simpa only [completed,ite_eq_left hi] using hi
    · simpa only [completed,ite_eq_right hi] using
        (inferInstance : IsProbabilityMeasure (Measure.dirac (P.pole (σ i))))
  let ν' (i : ℕ) : ProbabilityMeasure N := ⟨completed i,normalized i⟩
  have agree : ∀ᶠ i in atTop, (ν' i : Measure N) = ν i :=
    pr.mono fun i hi => show completed i = ν i from ite_eq_left hi
  have wcont : ContinuousOn w (⋃ j, range (e j)) := by
    intro z hz
    obtain ⟨j,p,rfl⟩ := mem_iUnion.mp hz
    apply ContinuousAt.continuousWithinAt
    change Tendsto w (𝓝 (e j p)) (𝓝 _)
    rw [← (he j).map_nhds_eq,tendsto_map'_iff]
    exact (cont j).continuousAt
  have openCover : IsOpen (⋃ j, range (e j) : Set (S.flow.Slice τ)) :=
    isOpen_iUnion (f := fun j => range (e j)) (fun j => (he j).isOpen_range)
  have aeCover := (mem_ae_iff_prob_eq_one openCover.measurableSet).mpr cover
  have wm := wcont.aemeasurable (μ := μ) openCover.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem (s := ⋃ j, range (e j)) aeCover] at wm
  refine ⟨wm,fun ψ => ?_⟩
  have law := closedLaw_tendsto_on_full_mass_charts μ' ν' e he row cover (fun n j C hc dis => by
    have obs l := P.original_strict_past_moving_potential_moments_on_given_rows full hH σ hσ
      (K (j l)) id strictMono_id τ.val (ht (j l)) x xs J hx hst (C l) (hc l)
      (row (j l)) (actual (j l))
    have sep := (P.original_strict_past_mass_of_disjoint_chart_union full hH σ id hσ strictMono_id
      (fun l => K (j l)) τ (fun l => ht (j l)) C hc (fun l => row (j l))
      (fun l => actual (j l)) dis).1
    have ms l : MeasurableSet (e (j l) '' C l) := ((hc l).image (he _).continuous).measurableSet
    apply (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mp
    change Tendsto (fun i => (ν' i : Measure N).real (⋃ l, row (j l) i '' C l)) atTop
      (𝓝 (μ.real (⋃ l, e (j l) '' C l)))
    rw [measureReal_iUnion_fintype dis ms]
    apply (tendsto_finsetSum Finset.univ fun l _ => (obs l).2.2.2.1).congr'
    filter_upwards [agree,sep,eventually_all.mpr (fun l => (obs l).1)] with i eq di ci
    let : IsProbabilityMeasure (ν i) := eq ▸ (ν' i).property
    rw [eq,measureReal_iUnion_fintype di (fun l => (ci l).measurableSet)
      (fun l => measure_ne_top _ _)]
    rfl) w f wm (cf.mono fun _ hi => hi.aemeasurable) cont conv
  have test := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp law ψ
  change Tendsto (fun i => ∫ z, ψ z ∂(ν' i : Measure N).map (f i)) atTop
    (𝓝 (∫ z, ψ z ∂μ.map w)) at test
  rw [integral_map wm ψ.continuous.aestronglyMeasurable] at test
  apply test.congr'
  filter_upwards [agree,cf] with i hi hcf
  rw [hi,
    integral_map hcf.aemeasurable ψ.continuous.aestronglyMeasurable]

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
