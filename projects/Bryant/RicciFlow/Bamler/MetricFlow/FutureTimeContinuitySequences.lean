/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FutureTimeContinuity
import RicciFlow.Bamler.MetricFlow.TimeContinuitySequences
import RicciFlow.Topology.Order.SequenceNeighborhood
/-! # Future sequence witnesses without support hypotheses
The source domain can be chosen to remove isolated sides and keep actual
strictly monotone sequences on every present side.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- At a least time the source sequence clause needs no support hypothesis.
The witness domain retains a neighborhood and monotone sequences on present sides. -/
theorem isTimeContinuousAt_iff_exists_local_monotone_sequences_of_least
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H) (t₀ : I)
    (hleast : ∀ t : I, t₀ ≤ t) {δ : ℝ} (hδ : 0 < δ)
    (hne : ∀ t : I, (t : ℝ) ∈ Ioo ((t₀ : ℝ) - δ) ((t₀ : ℝ) + δ) →
      Nonempty (F.Slice t)) :
    F.IsTimeContinuousAt t₀ ↔
    ∃ (J : Set ℝ) (hJI : J ⊆ I) (h₀ : (t₀ : ℝ) ∈ J),
      (∃ ε : ℝ, 0 < ε ∧ I ∩ Ioo ((t₀ : ℝ) - ε) ((t₀ : ℝ) + ε) ⊆ J) ∧
      ∃ ν : (F.restrict hJI).ConjugateHeatFlow,
        (∀ t, metricVariance
          (ν.probability t : Measure ((F.restrict hJI).Slice t)) (ν.probability t) ≠ ∞) ∧
        ((∀ s : J, (t₀ : ℝ) ≤ s) ∨
          ∃ u : ℕ → J, StrictMono u ∧ (∀ n, (u n : ℝ) < t₀) ∧
            Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) ∧
            Tendsto (fun n => gromovWassersteinOne
              (ν.probability (u n)) (ν.probability ⟨t₀, h₀⟩)) atTop (𝓝 0)) ∧
        ((∀ s : J, (s : ℝ) ≤ t₀) ∨
          ∃ u : ℕ → J, StrictAnti u ∧ (∀ n, (t₀ : ℝ) < u n) ∧
            Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t₀ : ℝ)) ∧
            Tendsto (fun n => gromovWassersteinOne
              (ν.probability (u n)) (ν.probability ⟨t₀, h₀⟩)) atTop (𝓝 0)) := by
  constructor
  · intro hc
    obtain ⟨J, hJI, h₀, ⟨ε, hε, hnear⟩, ν, hfin, hm⟩ :=
      (F.isTimeContinuousAt_iff_exists_local_conjugateHeatFlow_of_least
        hF t₀ hleast hδ hne).mp hc
    have hg := ν.tendsto_gromovWassersteinOne_of_continuousAt_mean
      (F.restrict hJI) (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin hm
    obtain ⟨K, hKJ, hK₀, ⟨εK, hεK, hnearK⟩, hL, hR⟩ :=
      hg.exists_restrict_with_strict_side_sequences
    have hKI : K ⊆ I := hKJ.trans hJI
    let νK : (F.restrict hKI).ConjugateHeatFlow :=
      ⟨fun t => ν.probability ⟨t, hKJ t.property⟩,
        fun s t hst => ν.reproduction ⟨s, hKJ s.property⟩ ⟨t, hKJ t.property⟩ hst⟩
    have hnearI : I ∩ Ioo ((t₀ : ℝ) - min ε εK) ((t₀ : ℝ) + min ε εK) ⊆ K := by
      intro t ht
      have hJ : t ∈ J := hnear ⟨ht.1, by
        constructor <;> linarith [ht.2.1, ht.2.2, min_le_left ε εK]⟩
      apply hnearK
      exact ⟨hJ, by constructor <;> linarith [ht.2.1, ht.2.2, min_le_right ε εK]⟩
    exact ⟨K, hKI, hK₀, ⟨min ε εK, lt_min hε hεK, hnearI⟩, νK,
      fun t => hfin ⟨t, hKJ t.property⟩, hL, hR⟩
  · rintro ⟨J, hJI, h₀, ⟨ε, hε, hnear⟩, ν, hfin, hL, hR⟩
    apply F.isTimeContinuousAt_of_local_conjugateHeatFlow_of_least
      hF t₀ hleast hJI h₀ hε hnear ν hfin
    apply (ν.continuousAt_mean_iff_sequences_gromovWassersteinOne
      (F.restrict hJI) (hF.restrict F hJI) ⟨t₀, h₀⟩ hfin).mpr
    constructor
    · rcases hL with hL | ⟨u, _, hu, hut, hug⟩
      · exact Or.inl (comap_nhdsLT_eq_bot_of_forall_ge ⟨t₀, h₀⟩ hL)
      · exact Or.inr ⟨u, hu, hut, hug⟩
    · rcases hR with hR | ⟨u, _, hu, hut, hug⟩
      · exact Or.inl (comap_nhdsGT_eq_bot_of_forall_le ⟨t₀, h₀⟩ hR)
      · exact Or.inr ⟨u, hu, hut, hug⟩
end Bamler.MetricFlow
