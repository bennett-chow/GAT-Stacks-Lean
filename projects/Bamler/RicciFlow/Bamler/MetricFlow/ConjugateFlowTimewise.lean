/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
/-! # Time-wise convergence of conjugate heat flows after a subsequence
Journal Theorem 6.15(a). Convergence of conjugate heat flows within a correspondence passes to
subsequences in the reindexed correspondence. After one subsequence chosen with summable
exceptional volumes, the convergence is time-wise at every ambient time of the limit truncation
outside one null set, and convergence that is time-wise at a time gives eventual embedding and
vanishing ambient transport of the embedded probabilities there.
-/
open Set Function MeasureTheory MeasureTheory.ProbabilityMeasure Filter
open scoped ENNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  {C : Correspondence.{u, v} F A} {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
  {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J : Set ℝ}

/-- Convergence time-wise at a retained time: the time is eventually embedded for the sources
and the limit, and the ambient transport of the embedded probabilities there tends to zero. -/
theorem ConjugateFlowConvergesWithin.eventually_wassersteinOnePrimal_le
    (h : ConjugateFlowConvergesWithin C S hS μ J) {t : ℝ} (ht : t ∈ J) :
    (∀ᶠ n in atTop, t ∈ S (some n) ∧ t ∈ C.commonTimes (some n) none) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∀ (hn : t ∈ S (some n)) (h₀ : t ∈ S none)
        (hc : t ∈ C.commonTimes (some n) none),
          wassersteinOnePrimal
            (((μ (some n)).probability ⟨t, hn⟩).map (C.embedding (some n) ⟨t, hc.1⟩))
            (((μ none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩)) ≤ ε := by
  obtain ⟨hJ0, -, E, -, hgood, -, hW⟩ := h
  have hgood' : ∀ᶠ n in atTop, t ∈ (S (some n) ∩ A) \ E n ∧ t ∈ C.commonTimes (some n) none :=
    hgood.mono fun n hn => by
      have h1 := hn.1 ⟨ht, hJ0 ht⟩
      exact ⟨h1, hn.2.2 (hn.2.1 ▸ h1)⟩
  refine ⟨hgood'.mono fun n hn => ⟨hn.1.1.1, hn.2⟩, fun ε hε => ?_⟩
  filter_upwards [hW ε hε, hgood'] with n hn hgn h₁ h₀ hc
  exact hn t h₁ h₀ hc hgn.1.2

/-- Convergence of conjugate heat flows passes to every subsequence, in the reindexed
correspondence, with the same retained set. -/
theorem ConjugateFlowConvergesWithin.comp_strictMono
    (h : ConjugateFlowConvergesWithin C S hS μ J) {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    ConjugateFlowConvergesWithin (C.reindex (Option.map κ)) (fun o => S (o.map κ))
      (fun o => hS (o.map κ)) (fun o => μ (o.map κ)) J := by
  obtain ⟨hJ0, hJn, E, hE, hgood, hvol, hW⟩ := h
  have hκt := hκ.tendsto_atTop
  exact ⟨hJ0, hκt.eventually hJn, fun k => E (κ k), fun k => hE (κ k), hκt.eventually hgood,
    hvol.comp hκt, fun ε hε => hκt.eventually (hW ε hε)⟩

/-- Journal Theorem 6.15(a): after passing to one subsequence, convergence of conjugate heat
flows within a correspondence is time-wise at every ambient time of the limit truncation
outside one null set, retaining the original set. -/
theorem ConjugateFlowConvergesWithin.exists_subsequence_timewise
    (h : ConjugateFlowConvergesWithin C S hS μ J) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ N : Set ℝ, volume N = 0 ∧
      ConjugateFlowConvergesWithin (C.reindex (Option.map κ)) (fun o => S (o.map κ))
        (fun o => hS (o.map κ)) (fun o => μ (o.map κ)) J ∧
      ∀ t ∈ (S none ∩ A) \ N,
        ConjugateFlowConvergesWithin (C.reindex (Option.map κ)) (fun o => S (o.map κ))
          (fun o => hS (o.map κ)) (fun o => μ (o.map κ)) (J ∪ {t}) := by
  have h' := h
  obtain ⟨hJ0, hJn, E, hE, hgood, hvol, hW⟩ := h'
  have hsmall (k : ℕ) : ∀ᶠ n in atTop, volume (E n) ≤ (2⁻¹ : ℝ≥0∞) ^ k :=
    hvol.eventually (ge_mem_nhds (ENNReal.pow_pos (by norm_num) k))
  obtain ⟨κ, hκ, hκk⟩ := extraction_forall_of_eventually hsmall
  have hκt := hκ.tendsto_atTop
  let N : Set ℝ := limsup (fun k => E (κ k)) atTop
  have hN : volume N = 0 := by
    refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hκk))
    rw [ENNReal.tsum_geometric]
    norm_num
  refine ⟨κ, hκ, N, hN, h.comp_strictMono hκ, fun t ht => ?_⟩
  have htE : ∀ᶠ k in atTop, t ∉ E (κ k) := by
    have := ht.2
    rw [mem_limsup_iff_frequently_mem, not_frequently] at this
    exact this
  have hgk := hκt.eventually hgood
  have hmem : ∀ᶠ k in atTop, t ∈ (S (some (κ k)) ∩ A) \ E (κ k) := by
    filter_upwards [hgk, htE] with k hk htk
    exact hk.2.1 ▸ (⟨ht.1, htk⟩ : t ∈ (S none ∩ A) \ E (κ k))
  refine ⟨union_subset hJ0 (singleton_subset_iff.mpr ht.1.1), ?_, fun k => E (κ k),
    fun k => hE (κ k), ?_, hvol.comp hκt, fun ε hε => hκt.eventually (hW ε hε)⟩
  · filter_upwards [hκt.eventually hJn, hmem] with k hk hkt
    exact union_subset hk (singleton_subset_iff.mpr hkt.1.1)
  · filter_upwards [hgk, hmem] with k hk hkt
    refine ⟨?_, hk.2.1, hk.2.2⟩
    rintro s ⟨hs | hs, hs0⟩
    · exact hk.1 ⟨hs, hs0⟩
    · rw [mem_singleton_iff.mp hs]
      exact hkt

/-- Journal Theorem 6.15(a) along any given subsequence, stated for the original
correspondence: after a further subsequence, at every ambient time of the limit truncation
outside one null set, the time is eventually embedded and the embedded probabilities converge
strictly. -/
theorem ConjugateFlowConvergesWithin.exists_subsequence_ae_strict
    (h : ConjugateFlowConvergesWithin C S hS μ J) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ N : Set ℝ, volume N = 0 ∧ ∀ t ∈ (S none ∩ A) \ N,
      (∀ᶠ k in atTop, t ∈ S (some (ns (κ k))) ∧ t ∈ C.commonTimes (some (ns (κ k))) none) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in atTop, ∀ (hn : t ∈ S (some (ns (κ k)))) (h₀ : t ∈ S none)
        (hc : t ∈ C.commonTimes (some (ns (κ k))) none),
          wassersteinOnePrimal
            (((μ (some (ns (κ k)))).probability ⟨t, hn⟩).map
              (C.embedding (some (ns (κ k))) ⟨t, hc.1⟩))
            (((μ none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩)) ≤ ε := by
  obtain ⟨-, -, E, -, hgood, hvol, hW⟩ := h
  have hnst := hns.tendsto_atTop
  have hsmall (k : ℕ) : ∀ᶠ n in atTop, volume (E (ns n)) ≤ (2⁻¹ : ℝ≥0∞) ^ k :=
    hnst.eventually (hvol.eventually (ge_mem_nhds (ENNReal.pow_pos (by norm_num) k)))
  obtain ⟨κ, hκ, hκk⟩ := extraction_forall_of_eventually hsmall
  have hg := (hns.comp hκ).tendsto_atTop
  refine ⟨κ, hκ, limsup (fun k => E (ns (κ k))) atTop, ?_, fun t ht => ?_⟩
  · refine measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hκk))
    rw [ENNReal.tsum_geometric]
    norm_num
  have htE : ∀ᶠ k in atTop, t ∉ E (ns (κ k)) := by
    have := ht.2
    rw [mem_limsup_iff_frequently_mem, not_frequently] at this
    exact this
  have hmem : ∀ᶠ k in atTop,
      t ∈ (S (some (ns (κ k))) ∩ A) \ E (ns (κ k)) ∧ t ∈ C.commonTimes (some (ns (κ k))) none := by
    filter_upwards [hg.eventually hgood, htE] with k hk htk
    have h1 : t ∈ (S none ∩ A) \ E (ns (κ k)) := ⟨ht.1, htk⟩
    exact ⟨hk.2.1 ▸ h1, hk.2.2 h1⟩
  refine ⟨hmem.mono fun k hk => ⟨hk.1.1.1, hk.2⟩, fun ε hε => ?_⟩
  filter_upwards [hg.eventually (hW ε hε), hmem] with k hk hkt hn h₀ hc
  exact hk t hn h₀ hc hkt.1.2
end Bamler.MetricFlow.Correspondence
