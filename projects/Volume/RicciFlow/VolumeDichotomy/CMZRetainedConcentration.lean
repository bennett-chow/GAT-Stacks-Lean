/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.PairVaryingConullLimit
import RicciFlow.Bamler.MetricFlow.PairTimewiseSubsequenceCompact

/-! # Concentration on a conull time domain retaining the prescribed CMZ time

Compact-time convergence alone does not give concentration at every actual
limit time. The timewise extraction does, however, preserve every designated
time in the ambient limit interval. This strengthens the retained-time part
of `exists_conull_isHConcentrated`, without changing the given limit or its
kernels at any surviving time.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open scoped Topology NNReal
universe u v
namespace Bamler.MetricFlowPair

/-- Compact-time convergence of concentrated sources gives a concentrated
conull restriction of the actual target, retaining every designated ambient
time. It does not assert concentration at the discarded times. -/
theorem ConvergesWithinOnCompacts.exists_conull_isHConcentrated_retaining
    {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    [∀ t, SeparableSpace (C.Space t)]
    (hI : (I none).OrdConnected) (h : ConvergesWithinOnCompacts P C J) {H : ℝ≥0}
    (hH : ∀ n, (P (some n)).flow.IsHConcentrated H) :
    ∃ G : Set ℝ, ∃ hG : G ⊆ (P none).times,
      volume (I none \ G) = 0 ∧ J ∩ I none ⊆ G ∧
        ((P none).flow.restrict hG).IsHConcentrated H := by
  obtain ⟨κ, -, E, hanti, hE, -, hnull, -, hconv, -⟩ := h.exists_subsequence_timewise hI
  let : ∀ t, SeparableSpace ((C.reindex (Option.map κ)).Space t) :=
    fun t => inferInstanceAs (SeparableSpace (C.Space t))
  let G := I none \ ⋂ N, E N
  have hGtimes : G ⊆ (P none).times := by
    intro t ht
    obtain ⟨N, hN⟩ : ∃ N, t ∉ E N := by
      simpa only [mem_iInter, not_forall] using ht.2
    have hwin : Icc t t ⊆ I none := by
      rw [Icc_self]
      exact singleton_subset_iff.mpr ht.1
    obtain ⟨n, hn⟩ := ((hconv N) t t hwin).2.1.exists
    exact (C.reindex (Option.map κ)).subset_domain none
      (hn.2 ⟨⟨ht.1, hN⟩, le_rfl, le_rfl⟩).2
  refine ⟨G, hGtimes, ?_, ?_, ?_⟩
  · apply measure_mono_null (t := ⋂ N, E N) _ hnull
    intro t ht
    by_contra hnot
    exact ht.2 ⟨ht.1, hnot⟩
  · intro t ht
    exact ⟨ht.2, fun hbad => ((hE 0).2 ht).2 (mem_iInter.mp hbad 0)⟩
  · intro s t hst x y
    obtain ⟨M, hM⟩ : ∃ M, (s : ℝ) ∉ E M := by
      simpa only [mem_iInter, not_forall] using s.2.2
    obtain ⟨N, hN⟩ : ∃ N, (t : ℝ) ∉ E N := by
      simpa only [mem_iInter, not_forall] using t.2.2
    have hs : (s : ℝ) ∈ I none \ E (max M N) :=
      ⟨s.2.1, fun hb => hM (hanti (le_max_left M N) hb)⟩
    have ht : (t : ℝ) ∈ I none \ E (max M N) :=
      ⟨t.2.1, fun hb => hN (hanti (le_max_right M N) hb)⟩
    exact ConvergesWithinOnCompacts.kernel_variance_le (I := fun o => I (o.map κ))
      (P := fun o => P (o.map κ)) hI (hconv (max M N)) (fun n => hH (κ n))
      ⟨s, hGtimes s.2⟩ ⟨t, hGtimes t.2⟩ hs ht hst x y

end Bamler.MetricFlowPair
