/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureTimeContinuity
import RicciFlow.Bamler.MetricFlow.TimeContinuityAmbientIntegral
/-! # Simultaneous ambients at a least time without full support
The family is chosen before all tested conjugate flows. Support agreement at
the least time follows from any later tested time; singleton domains contribute
only an empty punctured limit.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A reference at a least time supplies one ambient family for every tested
conjugate flow and time subset, without a support hypothesis. -/
theorem ConjugateHeatFlow.exists_simultaneous_ambient_of_least
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ T, metricVariance (ν.probability T : Measure (F.Slice T))
      (ν.probability T) ≠ ∞)
    (hleast : ∀ t : I, t₀ ≤ t)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (ν.probability t : Measure (F.Slice t)) (ν.probability t)).toReal) t₀) :
    ∃ e : ∀ t : ↥(I \ {(t₀ : ℝ)}),
        Metric.CommonEmbedding (F.Slice t₀) (F.Slice ⟨t, t.property.1⟩),
      ∀ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
        (μ : (F.restrict hJI).ConjugateHeatFlow),
        (∀ t, metricVariance
          (μ.probability t : Measure ((F.restrict hJI).Slice t)) (μ.probability t) ≠ ∞) →
        Tendsto (fun t : ↥(J \ {(t₀ : ℝ)}) =>
          ∫⁻ p, edist ((e ⟨t, hJI t.property.1, t.property.2⟩).left p.1)
            ((e ⟨t, hJI t.property.1, t.property.2⟩).right p.2)
            ∂μ.couplingBetween (F.restrict hJI) ⟨t₀, h₀⟩ ⟨t, t.property.1⟩)
          (comap (fun t : ↥(J \ {(t₀ : ℝ)}) => (t : ℝ)) (𝓝 (t₀ : ℝ))) (𝓝 0) := by
  let D := I \ {(t₀ : ℝ)}
  let l : Filter D := comap (fun t : D => (t : ℝ)) (𝓝 (t₀ : ℝ))
  let v : D → I := fun t => ⟨t, t.property.1⟩
  let s : D → I := fun t => min t₀ (v t)
  let t : D → I := fun t => max t₀ (v t)
  have hv : Tendsto v l (𝓝 t₀) := tendsto_subtype_rng.mpr tendsto_comap
  have hs : Tendsto s l (𝓝 t₀) := by
    simpa only [min_self] using (tendsto_const_nhds (x := t₀)).min hv
  have ht : Tendsto t l (𝓝 t₀) := by
    simpa only [max_self] using (tendsto_const_nhds (x := t₀)).max hv
  have hmean := (hc.tendsto.comp ht).sub (hc.tendsto.comp hs)
  simp only [sub_self] at hmean
  let err : D → ℝ≥0∞ := fun i => ENNReal.ofReal |(i : ℝ) - t₀|
  have herr : ∀ i, err i ≠ 0 := by
    intro i
    apply (ENNReal.ofReal_pos.mpr (abs_pos.mpr ?_)).ne'
    exact sub_ne_zero.mpr i.property.2
  have herr0 : Tendsto err l (𝓝 0) := by
    have h := ((tendsto_subtype_rng.mp hv).sub
      (tendsto_const_nhds (x := (t₀ : ℝ)))).abs
    simpa only [sub_self, abs_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  obtain ⟨δ, _, hδ0, W, hW, a, ha⟩ :=
    ν.exists_ambient_family_of_mean_gap F hF t₀ hfin l s t
      (fun _ => min_le_max) (tendsto_subtype_rng.mp hs) (tendsto_subtype_rng.mp ht)
      (Eventually.of_forall fun _ => le_max_left _ _) hmean err herr herr0
  let e : ∀ i : D, Metric.CommonEmbedding (F.Slice t₀) (F.Slice (v i)) :=
    fun i => F.orientCommonEmbedding t₀ (v i) (a i)
  refine ⟨e, ?_⟩
  intro J hJI h₀ μ hμfin
  let P := J \ {(t₀ : ℝ)}
  let lp : Filter P := comap (fun i : P => (i : ℝ)) (𝓝 (t₀ : ℝ))
  let f : P → D := fun i => ⟨i, hJI i.property.1, i.property.2⟩
  have hf : Tendsto f lp l := tendsto_comap_iff.mpr tendsto_comap
  let tJ : J := ⟨t₀, h₀⟩
  let vJ : P → J := fun i => ⟨i, i.property.1⟩
  let sJ : P → J := fun i => min tJ (vJ i)
  let uJ : P → J := fun i => max tJ (vJ i)
  let νJ : (F.restrict hJI).ConjugateHeatFlow :=
    ⟨fun t => ν.probability ⟨t, hJI t.property⟩,
      fun s t hst => ν.reproduction ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst⟩
  by_cases hfut : ∃ T : J, tJ < T
  · have hvJ : Tendsto vJ lp (𝓝 tJ) := tendsto_subtype_rng.mpr tendsto_comap
    have hsJ : Tendsto sJ lp (𝓝 tJ) := by
      simpa only [min_self] using (tendsto_const_nhds (x := tJ)).min hvJ
    have huJ : Tendsto uJ lp (𝓝 tJ) := by
      simpa only [max_self] using (tendsto_const_nhds (x := tJ)).max hvJ
    have hsupport : (μ.probability tJ : Measure ((F.restrict hJI).Slice tJ)).support ⊆
        (νJ.probability tJ : Measure ((F.restrict hJI).Slice tJ)).support := by
      obtain ⟨T, hT⟩ := hfut
      exact (μ.support_eq (F.restrict hJI) νJ tJ T hT).subset
    have hcost := νJ.tendsto_ambient_cost_of_reference_good_sets (F.restrict hJI)
      (hF.restrict F hJI) μ tJ hμfin
      hsupport
      lp sJ uJ (fun _ => min_le_max) (tendsto_subtype_rng.mp hsJ)
      (tendsto_subtype_rng.mp huJ) (Eventually.of_forall fun _ => le_max_left _ _)
      (fun i => δ (f i)) (hδ0.comp hf) (fun i => W (f i)) (fun i => (hW (f i)).1)
      (fun i => (hW (f i)).2) (fun i => a (f i)) (fun i => ha (f i))
    apply hcost.congr'
    apply Eventually.of_forall
    intro i
    refine (μ.lintegral_orientCommonEmbedding (F.restrict hJI) tJ (vJ i) (a (f i))).symm.trans ?_
    apply lintegral_congr
    intro p
    exact F.orientCommonEmbedding_restrict_edist hJI tJ (vJ i) (a (f i)) p.1 p.2
  · have hempty : ∀ i : P, False := by
      intro i
      have hi : (⟨i, i.property.1⟩ : J) = tJ := by
        apply le_antisymm
        · exact le_of_not_gt (fun h => hfut ⟨⟨i, i.property.1⟩, h⟩)
        · exact hleast ⟨i, hJI i.property.1⟩
      exact i.property.2 (congrArg Subtype.val hi)
    have hbot : lp = ⊥ := eventually_false_iff_eq_bot.mp (Eventually.of_forall hempty)
    change Tendsto _ lp _
    rw [hbot]
    exact tendsto_bot
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- At a least time, a local reference gives a single ambient family for all
tested flows without full-support hypotheses. -/
theorem hasSimultaneousAmbientAt_of_local_conjugateHeatFlow_of_least
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t₀ : I) (hleast : ∀ t : I, t₀ ≤ t)
    {N : Set ℝ} (hNI : N ⊆ I) (h₀N : (t₀ : ℝ) ∈ N)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ N)
    (ν : (F.restrict hNI).ConjugateHeatFlow)
    (hfin : ∀ T, metricVariance
      (ν.probability T : Measure ((F.restrict hNI).Slice T)) (ν.probability T) ≠ ∞)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (ν.probability t : Measure ((F.restrict hNI).Slice t))
      (ν.probability t)).toReal) ⟨t₀, h₀N⟩) :
    F.HasSimultaneousAmbientAt t₀ := by
  obtain ⟨a, ha⟩ := ν.exists_simultaneous_ambient_of_least (F.restrict hNI)
    (hF.restrict F hNI) ⟨t₀, h₀N⟩ hfin (fun t => hleast ⟨t, hNI t.property⟩) hc
  refine ⟨N, hNI, h₀N, ⟨ε, hε, hnear⟩, a, ?_⟩
  intro J hJI h₀J μ hμfin
  let L := J ∩ N
  have hLN : L ⊆ N := inter_subset_right
  let μL : ((F.restrict hNI).restrict hLN).ConjugateHeatFlow :=
    ⟨fun t => μ.probability ⟨t, t.property.1⟩,
      fun s t hst => μ.reproduction ⟨s, s.property.1⟩ ⟨t, t.property.1⟩ hst⟩
  exact ha L hLN ⟨h₀J, h₀N⟩ μL (fun t => hμfin ⟨t, t.property.1⟩)

/-- The future simultaneous-ambient criterion drops both support hypotheses.
The actual local reference is supplied by nearby nonempty slices. -/
theorem isTimeContinuousAt_iff_hasSimultaneousAmbientAt_of_least
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t₀ : I) (hleast : ∀ t : I, t₀ ≤ t)
    {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ t : I, (t : ℝ) ∈ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) →
      Nonempty (F.Slice t)) :
    F.IsTimeContinuousAt t₀ ↔ F.HasSimultaneousAmbientAt t₀ := by
  refine ⟨?_, HasSimultaneousAmbientAt.isTimeContinuousAt F t₀⟩
  intro hc
  obtain ⟨N, hNI, h₀N, ⟨ε, hε, hnear⟩, ν, hfin, hmean⟩ :=
    (F.isTimeContinuousAt_iff_exists_local_conjugateHeatFlow_of_least
      hF t₀ hleast hδ hne).mp hc
  exact F.hasSimultaneousAmbientAt_of_local_conjugateHeatFlow_of_least
    hF t₀ hleast hNI h₀N hε hnear ν hfin hmean
end Bamler.MetricFlow
