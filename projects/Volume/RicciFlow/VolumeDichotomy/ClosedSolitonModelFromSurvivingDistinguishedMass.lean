/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.SolitonReverse
import RicciFlow.VolumeDichotomy.ClosedDistinguishedMeasureAcrossOverlappingLocalFlows
import RicciFlow.VolumeDichotomy.ClosedHeatLawFromSurvivingChartFamilies

/-! # Identifying the soliton model of the chosen conjugate measure at one dilation -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology NNReal ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- A measurable endpoint map is measure preserving when it agrees with the traced
maps on countable chart coverings of asymptotically full source probability. Only the
restricted laws on the prescribed patches and the source loss are needed. -/
theorem closedEndpoint_map_probability_of_surviving_charts
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : X → Y) (mf : Measurable f)
    {U : ℕ → ℕ → Type*} [∀ n i, MeasurableSpace (U n i)]
    (e : (n i : ℕ) → U n i → X) (j : (n i : ℕ) → U n i → Y)
    (me : ∀ n i, MeasurableEmbedding (e n i)) (mj : ∀ n i, MeasurableEmbedding (j n i))
    (inj : Injective f) (endpoint : ∀ n i x, f (e n i x) = j n i x)
    (law : ∀ n i, (μ.comap (e n i)).map (j n i) = ν.restrict (range (j n i)))
    (loss : Tendsto (fun n => μ (⋃ i, range (e n i))ᶜ) atTop (𝓝 0)) : μ.map f = ν := by
  have nonempty : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  let y₀ : Y := Classical.choice nonempty
  have localLaw (n : ℕ) :
      (μ.restrict (⋃ i, range (e n i))).map f = ν.restrict (⋃ i, range (j n i)) := by
    have matching (i k : ℕ) (x : U n i) (y : U n k) :
        e n i x = e n k y ↔ j n i x = j n k y := by
      rw [← endpoint,← endpoint]
      exact inj.eq_iff.symm
    obtain ⟨g,_,agrees,map⟩ := closedDistinguishedTransport_on_union_of_local_flows μ ν y₀
      (e n) (j n) (me n) (mj n) matching (law n)
    apply Eq.trans (Measure.map_congr _ ) map
    apply (ae_restrict_iff' (MeasurableSet.iUnion (fun i => (me n i).measurableSet_range))).mpr
    filter_upwards [] with x hx
    obtain ⟨i,y,rfl⟩ := mem_iUnion.mp hx
    exact (endpoint n i y).trans (agrees i y).symm
  have whole := closedHeatLaw_eq_of_vanishing_source_loss μ ν f id mf measurable_id _ _
    (fun n => MeasurableSet.iUnion (fun i => (me n i).measurableSet_range)) loss
    (fun n => (localLaw n).trans (Measure.map_id.symm))
  simpa only [Measure.map_id] using whole

/-- A self-similarity of the metric flow specifies the actual soliton action for the
chosen conjugate heat flow once its half-scale map preserves the distinguished measures.
The action agrees with the given geometric dilation at every scale, including every point
outside the measured chart patches. No entropy or moment hypothesis is introduced. -/
theorem closedSolitonModel_of_half_scale_mass {I : Set ℝ} {hI : IsSolitonTimes I}
    {F : MetricFlow.{u} I} (S : SelfSimilarity hI F) {H : ℝ≥0} (conc : F.IsHConcentrated H)
    {t₀ : I} (occupied : Nonempty (F.Slice t₀)) (μ : F.ConjugateHeatFlow)
    (half : ∀ t, (μ.probability t : Measure (F.Slice t)).map
      (S.psi (1 / 2) IsSolitonTimes.half_pos IsSolitonTimes.half_le_one t) =
        μ.probability (hI.quarterTime t)) :
    ∃ model : SolitonModel hI F μ (NormalizedSlice hI F t₀),
      (∀ t x, model.phi t x = NormalizedSlice.mk hI F t₀ (S.transfer t t₀ x)) ∧
      ∀ (c : ℝ≥0) (pos : 0 < c) (small : c ≤ 1) t x,
        model.psi c pos small t x = S.psi c pos small t x := by
  have equal := S.eq_flow_of_map_psi_half conc occupied μ half
  subst μ
  exact ⟨S.model conc occupied,S.model_phi conc occupied,S.model_psi conc occupied⟩

end RicciFlow.VolumeDichotomy
