/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateWitnessLocal
import RicciFlow.Bamler.MetricFlow.TimeContinuityWitness
/-! # Future continuity without support assumptions
At a least time, any local finite-variance conjugate witness suffices. Tested
flows agree in support whenever their common domain has a later time.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- At a least time, any finite-variance conjugate flow tests universal
continuity; support agreement follows whenever a tested domain has a later time. -/
theorem isTimeContinuousAt_of_conjugateHeatFlow_of_least
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (ν : F.ConjugateHeatFlow) (t₀ : I) (h₀ : ∀ t : I, t₀ ≤ t)
    (hfin : ∀ t, metricVariance (ν.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (ν.probability t : Measure (F.Slice t)) (ν.probability t)).toReal) t₀) :
    F.IsTimeContinuousAt t₀ := by
  intro J hJI htJ μ hμfin
  let T : J := ⟨t₀, htJ⟩
  let G := F.restrict hJI
  let νJ : G.ConjugateHeatFlow :=
    ⟨fun t => ν.probability ⟨t, hJI t.property⟩,
      fun s t hst => ν.reproduction ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst⟩
  by_cases hfut : ∃ t : J, T < t
  · obtain ⟨t, ht⟩ := hfut
    apply νJ.continuousAt_mean_of_other_support_subset G
      (hF.restrict F hJI) μ T (fun s => hfin ⟨s, hJI s.property⟩) hμfin
      (μ.support_eq G νJ T t ht).subset
    exact hc.tendsto.comp ((continuous_inclusion hJI).tendsto T)
  · have heq (t : J) : t = T := by
      apply le_antisymm
      · exact le_of_not_gt (fun ht => hfut ⟨t, ht⟩)
      · exact h₀ ⟨t, hJI t.property⟩
    have hm : (fun t : J => (metricMeanDistance
        (μ.probability t : Measure (G.Slice t)) (μ.probability t)).toReal) =
        fun _ => (metricMeanDistance (μ.probability T : Measure (G.Slice T))
          (μ.probability T)).toReal := by
      funext t
      rw [heq t]
    change ContinuousAt (fun t : J => (metricMeanDistance
      (μ.probability t : Measure (G.Slice t)) (μ.probability t)).toReal) T
    rw [hm]
    exact continuousAt_const
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The local version at a least time needs no support assumption. -/
theorem isTimeContinuousAt_of_local_conjugateHeatFlow_of_least
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t₀ : I) (hleast : ∀ t : I, t₀ ≤ t)
    {J : Set ℝ} (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J)
    (ν : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance
      (ν.probability t : Measure ((F.restrict hJI).Slice t)) (ν.probability t) ≠ ∞)
    (hc : ContinuousAt (fun t => (metricMeanDistance
      (ν.probability t : Measure ((F.restrict hJI).Slice t))
      (ν.probability t)).toReal) ⟨t₀, h₀⟩) :
    F.IsTimeContinuousAt t₀ := by
  apply IsTimeContinuousAt.of_restrict_of_mem_nhds F hJI t₀ h₀
  · have hn := (continuous_subtype_val.tendsto t₀).eventually
      (Ioo_mem_nhds (show (t₀ : ℝ) - ε < t₀ by linarith)
        (show (t₀ : ℝ) < t₀ + ε by linarith))
    exact hn.mono fun t ht => hnear ⟨t.property, ht⟩
  · exact (F.restrict hJI).isTimeContinuousAt_of_conjugateHeatFlow_of_least
      (hF.restrict F hJI) ν ⟨t₀, h₀⟩ (fun t => hleast ⟨t, hJI t.property⟩) hfin hc

/-- The future witness equivalence at a least time drops both support hypotheses.
Local nonemptiness is retained only to produce an actual probability witness. -/
theorem isTimeContinuousAt_iff_exists_local_conjugateHeatFlow_of_least
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t₀ : I) (hleast : ∀ t : I, t₀ ≤ t)
    {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ t : I, (t : ℝ) ∈ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) →
      Nonempty (F.Slice t)) :
    F.IsTimeContinuousAt t₀ ↔
    ∃ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
      ∃ ν : (F.restrict hJI).ConjugateHeatFlow,
        (∀ t, metricVariance
          (ν.probability t : Measure ((F.restrict hJI).Slice t)) (ν.probability t) ≠ ∞) ∧
        ContinuousAt (fun t => (metricMeanDistance
          (ν.probability t : Measure ((F.restrict hJI).Slice t))
          (ν.probability t)).toReal) ⟨t₀, h₀⟩ := by
  constructor
  · intro hc
    obtain ⟨J, hJI, h₀, hnear, ν, hfin⟩ :=
      F.exists_local_finiteVariance_conjugateHeatFlow_of_local_nonempty hF t₀ hδ hne
    exact ⟨J, hJI, h₀, hnear, ν, hfin, hc J hJI h₀ ν hfin⟩
  · rintro ⟨J, hJI, h₀, ⟨ε, hε, hnear⟩, ν, hfin, hc⟩
    exact F.isTimeContinuousAt_of_local_conjugateHeatFlow_of_least hF t₀ hleast
      hJI h₀ hε hnear ν hfin hc
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The future-continuity witness criterion on the original flow. Both support
hypotheses are absent; nonempty nearby future slices supply the witness. -/
theorem isFutureContinuousAt_iff_exists_local_conjugateHeatFlow
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ t : I, t₀ ≤ t → (t : ℝ) < (t₀ : ℝ) + δ → Nonempty (F.Slice t)) :
    F.IsFutureContinuousAt t₀ ↔
      let P := I ∩ Ici (t₀ : ℝ)
      let G := F.restrict (show P ⊆ I from inter_subset_left)
      ∃ (J : Set ℝ) (hJP : J ⊆ P) (h₀ : (t₀ : ℝ) ∈ J),
        (∃ ε : ℝ, 0 < ε ∧ P ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
        ∃ ν : (G.restrict hJP).ConjugateHeatFlow,
          (∀ t, metricVariance
            (ν.probability t : Measure ((G.restrict hJP).Slice t)) (ν.probability t) ≠ ∞) ∧
          ContinuousAt (fun t => (metricMeanDistance
            (ν.probability t : Measure ((G.restrict hJP).Slice t))
            (ν.probability t)).toReal) ⟨t₀, h₀⟩ := by
  let P := I ∩ Ici (t₀ : ℝ)
  have hPI : P ⊆ I := inter_subset_left
  let G := F.restrict hPI
  let T : P := ⟨t₀, t₀.property, (show (t₀ : ℝ) ≤ t₀ from le_rfl)⟩
  change G.IsTimeContinuousAt T ↔ _
  exact G.isTimeContinuousAt_iff_exists_local_conjugateHeatFlow_of_least
    (hF.restrict F hPI) T (fun t => t.property.2) hδ
    (fun t ht => hne ⟨t, t.property.1⟩ t.property.2 ht.2)

/-- At a least time, variance continuity of any local finite-variance conjugate
flow implies universal time continuity without a support assumption. -/
theorem isTimeContinuousAt_of_local_variance_continuous_of_least
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (t₀ : I) (hleast : ∀ t : I, t₀ ≤ t)
    {J : Set ℝ} (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J)
    {ε : ℝ} (hε : 0 < ε)
    (hnear : I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J)
    (ν : (F.restrict hJI).ConjugateHeatFlow)
    (hfin : ∀ t, metricVariance
      (ν.probability t : Measure ((F.restrict hJI).Slice t)) (ν.probability t) ≠ ∞)
    (hv : ContinuousAt (fun t => (metricVariance
      (ν.probability t : Measure ((F.restrict hJI).Slice t))
      (ν.probability t)).toReal) ⟨t₀, h₀⟩) :
    F.IsTimeContinuousAt t₀ :=
  F.isTimeContinuousAt_of_local_conjugateHeatFlow_of_least hF t₀ hleast
    hJI h₀ hε hnear ν hfin
    (ν.continuousAt_metricMeanDistance_of_variance (F.restrict hJI)
      (hF.restrict F hJI) ν hfin ⟨t₀, h₀⟩ hv)
end Bamler.MetricFlow
