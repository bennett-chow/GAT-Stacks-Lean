/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientAtlasNash
import RicciFlow.VolumeDichotomy.ClosedOriginalTruncatedPotentialOnGivenRows
import RicciFlow.VolumeDichotomy.ClosedTruncatedMeanOnFullMassTests

/-! # Density truncation on an entire prescribed ancient slice -/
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


/-- Moving poles and their comparison maps determine the whole truncated potential
mean, for each cutoff separately. Full mass is needed only for the earlier atlas
with respect to the kernel of this particular later pole. -/
theorem original_truncated_mean_on_full_mass_ancient_atlas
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
    (hst : τ.val < (x.time : ℝ)) (hpole : Q.HasSingletonSlice h) (δ : ℝ) :
    let S := physicalRows[P,σ] none
    let μ := S.flow.kernel τ x.time hst.le x.point
    let e (j : ι) := (K j).lim.slice ⟨τ.val, interior_subset (ht j)⟩
    let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * ((x.time : ℝ) - τ.val))
    let F (y : S.flow.Slice τ) := -Real.log (S.flow.regularPartHeatKernel x ⟨τ, y⟩) - A
    let H i := heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
      (P.ricciFlow (σ i)).locallySmooth
    let ν i := conjugateKernelMeasure (P.metric (σ i)) (H i) (xs i).time (xs i).point.val τ.val
    let f i := kernelPotential (P.metric (σ i)) (H i) τ.val (xs i).time (xs i).point.val
    let cut (w : ℝ) := positiveSourceTimeTransition δ δ (Real.exp (-w)) * w
    μ (⋃ j, range (e j)) = 1 →
      Tendsto (fun i => ∫ y, cut (f i y) ∂ν i) atTop (𝓝 (∫ y, cut (F y) ∂μ)) := by
  classical
  intro S μ e A F H ν f cut cover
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
  have Fsq := (P.original_nash_limit_on_full_mass_ancient_atlas full hH σ hσ K τ ht
    x xs J hx hst hpole cover).1.1
  have age := ((physicalMaps[P,σ]).pointConvergesWithin_iff _ _ _).mp hx
  obtain ⟨budget, bound⟩ := P.original_window_kernel_potential_square_bound τ.property.1 R
  have good : ∀ᶠ i in atTop, IsProbabilityMeasure (ν i) ∧ MemLp (f i) 2 (ν i) ∧
      (∫ y, f i y ^ 2 ∂ν i) ≤ budget := by
    filter_upwards [window, hσ.tendsto_atTop.eventually bound, hσ.tendsto_atTop.eventually
      (P.original_band_kernel_potential_variance τ.property.1),
      age.1.eventually (Ioi_mem_nhds hst)] with i hi hb hv before
    have hm := hv τ.val (xs i).time le_rfl before (xs i).time.2.2.2 (xs i).point.val
    exact ⟨hm.1, hm.2.1, hb (z i) hi τ.val le_rfl before⟩
  have masses (k : ℕ) : Tendsto (fun i => (ν i).real (⋃ l, D' k l i)) atTop
      (𝓝 (μ.real (⋃ l, B k l))) := by
    rw [measureReal_iUnion_fintype (dis k) (hB k)]
    apply (tendsto_finsetSum Finset.univ fun l _ => (obs k l).2.2.2.1).congr'
    filter_upwards [rows k, eventually_all.mpr (agree k), good] with i hd eqs hgood
    let : IsProbabilityMeasure (ν i) := hgood.1
    rw [measureReal_iUnion_fintype hd (fun l => (compact k l i).measurableSet)]
    apply Finset.sum_congr rfl
    intro l _
    rw [eqs l]
    rfl
  apply closedKernel_truncated_mean_of_full_mass_comparisons μ F Fsq ν f good
    (fun k => ⋃ j, B k j) (fun k i => ⋃ j, D' k j i)
    (fun k => MeasurableSet.iUnion (hB k))
    (fun k i => MeasurableSet.iUnion fun j => (compact k j i).measurableSet)
    (mass.congr fun k => (measureReal_iUnion_fintype (dis k) (hB k)).symm) masses δ
  · intro k
    have piece (l : Fin (n k)) :=
      P.original_truncated_potential_on_given_rows full hH σ hσ (K (j k l)) id strictMono_id
        τ.val (ht (j k l)) x xs J hx hst (C k l) (hC k l) (emb (j k l)) (actual (j k l)) δ
    rw [integral_iUnion_fintype (hB k) (dis k) (fun l => (piece l).1)]
    apply (tendsto_finsetSum Finset.univ fun l _ => (piece l).2).congr'
    filter_upwards [rows k, eventually_all.mpr (agree k), good] with i hd eqs hgood
    have cw : Continuous cut := ((positiveSourceTimeTransition_contDiff δ δ).continuous.comp
      (Real.continuous_exp.comp continuous_neg)).mul continuous_id
    have int : Integrable (fun y => cut (f i y)) (ν i) := by
      let : IsProbabilityMeasure (ν i) := hgood.1
      apply (hgood.2.1.integrable (by norm_num)).norm.mono'
        (cw.comp_aestronglyMeasurable hgood.2.1.aestronglyMeasurable)
      apply Eventually.of_forall
      intro y
      simp only [Real.norm_eq_abs]
      exact (abs_mul _ _).trans_le (mul_le_of_le_one_left (abs_nonneg _)
        ((abs_of_nonneg (Real.smoothTransition.nonneg _)).le.trans
          (Real.smoothTransition.le_one _)))
    rw [integral_iUnion_fintype (fun l => (compact k l i).measurableSet) hd
      (fun _ => int.integrableOn)]
    apply Finset.sum_congr rfl
    intro l _
    rw [eqs l]
    rfl

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
