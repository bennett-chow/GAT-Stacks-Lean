/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPotentialMomentsOnGivenRows
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowNashLimit
import RicciFlow.VolumeDichotomy.ClosedPrescribedSliceIntegralCores
import RicciFlow.VolumeDichotomy.ClosedExhaustingFamilyMeasurability
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryReindexedBall
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientPointConvergence

/-! # Pointed Nash entropy on a full-mass original ancient atlas -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal ENNReal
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


/-- For a convergent moving pole on the original rows, full mass of the
prescribed slice charts gives the full pointed Nash entropy limit. No chart
partition, convergent integral, or integrability of the physical log density
is supplied as a hypothesis. Each chart is evaluated on its original rows. -/
theorem original_nash_limit_on_full_mass_ancient_atlas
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
    (hst : τ.val < (x.time : ℝ)) (hpole : Q.HasSingletonSlice h) :
    let S := physicalRows[P,σ] none
    let μ := S.flow.kernel τ x.time hst.le x.point
    let e (j : ι) := (K j).lim.slice ⟨τ.val, interior_subset (ht j)⟩
    let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((x.time : ℝ) - τ.val))
    let F (y : S.flow.Slice τ) := -Real.log (S.flow.regularPartHeatKernel x ⟨τ, y⟩) - A
    let H i := heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
      (P.ricciFlow (σ i)).locallySmooth
    μ (⋃ j, range (e j)) = 1 → (MemLp F 2 μ ∧
        Tendsto (fun i => pointedNashEntropy (P.metric (σ i)) (H i) τ.val (xs i).time
          (xs i).point.val) atTop (𝓝 ((∫ y, F y ∂μ) - (Module.finrank ℝ E : ℝ) / 2))) ∧
      ∀ B : ℝ,
        (∀ᶠ i in atTop, (∫ y, (kernelPotential (P.metric (σ i)) (H i) τ.val
          (xs i).time (xs i).point.val y) ^ 2 ∂conjugateKernelMeasure (P.metric (σ i))
            (H i) (xs i).time (xs i).point.val τ.val) ≤ B) → (∫ y, F y ^ 2 ∂μ) ≤ B := by
  classical
  intro S μ e A F H cover
  let : BorelSpace N := ⟨rfl⟩
  let Z := extend (P := physicalRows[P,σ]) x xs
  let W (o : Option ℕ) := P.originalOpenPoint (o.map σ) (Z o)
  have conv := P.original_strict_past_point_converges σ hσ Z hx
  have conv0 : (P.comparison.reindex (Option.map σ)).PointConvergesWithin
      (fun o => (W o).time) (fun o => (W o).point) ∅ := by
    refine ⟨conv.1, fun a b hab => ?_⟩
    obtain ⟨_, _, E, hE, hgood, hvol, hW⟩ := conv.2 a b hab
    exact ⟨by simp, .of_forall (fun _ => by simp), E, hE,
      hgood.mono (fun _ hn => ⟨by simp, hn.2⟩), hvol, hW⟩
  obtain ⟨R, _, inside⟩ := P.exists_reindexed_original_terminal_ball σ hσ full hH hpole W conv0
    (show ((W none).time : ℝ) < h from x.time.2.1)
  let z i := W (some i)
  have window : ∀ᶠ i in atTop,
      z i ∈ (P.poleRows (some (σ i))).flow.starBall (P.terminalRow (σ i)) R := by
    filter_upwards [inside] with i hi
    obtain ⟨_, hb, hz⟩ := hi
    rwa [starBall_eq_parabolicBall hb]
  let : IsProbabilityMeasure μ := (S.flow.kernelProbability τ x.time hst.le x.point).property
  have hacc : IsLeftAccumulationTime S.times τ.val :=
    isLeftAccumulationTime_of_Ioo_subset (a := τ.val - 1) (by linarith)
      (fun q hq => (P.originalOpenPairs_times full none).ge (hq.2.trans τ.property.1))
  have he j : Topology.IsOpenEmbedding (e j) :=
    (K j).lim.isOpenEmbedding_slice (interior_subset (ht j)) hacc
  obtain ⟨n, j, C, hC, dis, mass, _⟩ := exists_prescribed_slice_integral_cores μ e he cover
  let B (k : ℕ) (l : Fin (n k)) := e (j k l) '' C k l
  have hB k l : MeasurableSet (B k l) :=
    ((hC k l).image (he (j k l)).continuous).measurableSet
  let emb (j : ι) (i : ℕ) (p : (K j).lim.Carrier) : N :=
    if hi : τ.val ∈ ((K j).chart i).times then
      (((K j).chart i).slice ⟨τ.val, hi⟩ ((K j).toCarrier i p)).val else P.pole (σ i)
  have actual (j : ι) : ∀ᶠ i in atTop, ∃ hi : τ.val ∈ ((K j).chart i).times, ∀ p,
      emb j i p = (((K j).chart i).slice ⟨τ.val, hi⟩ ((K j).toCarrier i p)).val := by
    filter_upwards [(K j).eventually_embedding] with i hi
    have mem := hi.1 (interior_subset (ht j))
    exact ⟨mem, fun p => dite_eq_left mem⟩
  let D (k : ℕ) (l : Fin (n k)) (i : ℕ) := emb (j k l) i '' C k l
  have obs (k : ℕ) (l : Fin (n k)) :=
    P.original_strict_past_moving_potential_moments_on_given_rows full hH σ hσ (K (j k l))
      id strictMono_id τ.val (ht (j k l)) x xs J hx hst (C k l) (hC k l) (emb (j k l))
      (actual (j k l))
  let D' (k : ℕ) (l : Fin (n k)) (i : ℕ) := if IsCompact (D k l i) then D k l i else ∅
  have compact k l i : IsCompact (D' k l i) := by
    dsimp only [D']
    split
    · assumption
    · exact isCompact_empty
  have agree k l : ∀ᶠ i in atTop, D' k l i = D k l i :=
    (obs k l).1.mono fun i h => ite_eq_left h
  have rows (k : ℕ) : ∀ᶠ i in atTop, Pairwise fun l m => Disjoint (D' k l i) (D' k m i) := by
    have sep := (P.original_strict_past_mass_of_disjoint_chart_union full hH σ id hσ strictMono_id
      (fun l => K (j k l)) τ (fun l => ht (j k l)) (C k) (hC k) (fun l => emb (j k l))
      (fun l => actual (j k l)) (dis k)).1
    filter_upwards [sep, eventually_all.mpr (agree k)] with i hi eqs l m ne
    rw [eqs l, eqs m]
    exact hi ne
  have meas := closedKernel_aestronglyMeasurable_of_compact_families μ F n B hB dis mass
    (fun k l => (obs k l).2.1.aestronglyMeasurable)
  have age := ((physicalMaps[P,σ]).pointConvergesWithin_iff _ _ _).mp hx
  constructor
  · apply P.original_nash_limit_from_local_potential_moments τ.val τ.property.1 σ hσ.tendsto_atTop
      z (age.1.eventually (Ioi_mem_nhds hst)) R window μ F meas n B D' hB compact dis rows mass
      (fun k l => (obs k l).2.2.1)
    · intro k l
      exact (obs k l).2.2.2.1.congr' ((agree k l).mono fun _ hi => by
        dsimp only
        rw [hi]
        rfl)
    · intro k l
      exact (obs k l).2.2.2.2.1.congr' ((agree k l).mono fun _ hi => by
        dsimp only
        rw [hi]
        rfl)
    · intro k l
      exact (obs k l).2.2.2.2.2.congr' ((agree k l).mono fun _ hi => by
        dsimp only
        rw [hi]
        rfl)
  · intro budget bound
    let ν i := conjugateKernelMeasure (P.metric (σ i)) (H i) (xs i).time (xs i).point.val τ.val
    let f i := kernelPotential (P.metric (σ i)) (H i) τ.val (xs i).time (xs i).point.val
    have rowBound : ∀ᶠ i in atTop, Integrable (fun y => f i y ^ 2) (ν i) ∧
        (∫ y, f i y ^ 2 ∂ν i) ≤ budget := by
      filter_upwards [bound, hσ.tendsto_atTop.eventually
        (P.original_band_kernel_potential_variance τ.property.1),
        age.1.eventually (Ioi_mem_nhds hst)] with i hi var before
      exact ⟨(var τ.val (xs i).time le_rfl before (xs i).time.2.2.2
        (xs i).point.val).2.1.integrable_sq, hi⟩
    exact (closedKernel_limit_mean_of_compact_square_tests μ F meas ν f n B D' hB
      (fun k l i => (compact k l i).measurableSet) dis rows mass
      (fun k l => (obs k l).2.2.1)
      (fun k l => (obs k l).2.2.2.2.2.congr' ((agree k l).mono fun _ hi => by
        dsimp only
        rw [hi]
        rfl))
      rowBound).2.1

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
