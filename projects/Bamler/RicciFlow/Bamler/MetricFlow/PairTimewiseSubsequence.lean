/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceTimewiseSubsequence
import RicciFlow.Bamler.MetricFlow.PairConvergenceWithin
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
/-! # Journal Lemma 6.3 on the whole time domain -/
universe u v w
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Bamler.MetricFlowPair
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ}
/-- Journal Lemma6.3 on the whole domain, including varying original pair domains:
one subsequence, decreasing exceptional subsets of the LIMIT ambient domain,
null intersection, and uniform convergence on each entire complement. The same
subsequence converges time-wise outside the null intersection and retains J. -/
theorem ConvergesWithin.exists_subsequence_timewise
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}
    (h : ConvergesWithin P C J) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ E : ℕ → Set ℝ, Antitone E ∧
      (∀ N, E N ⊆ I none ∧ J ⊆ I none \ E N) ∧
      Tendsto (fun N => volume (E N)) atTop (𝓝 0) ∧ volume (⋂ N, E N) = 0 ∧
      ConvergesWithin (fun o => P (o.map κ)) (C.reindex (Option.map κ)) J ∧
      (∀ N, ConvergesWithin (fun o => P (o.map κ)) (C.reindex (Option.map κ)) (I none \ E N)) ∧
      ∀ t ∈ I none \ ⋂ N, E N,
        ConvergesWithin (fun o => P (o.map κ)) (C.reindex (Option.map κ)) (J ∪ {t}) := by
  obtain ⟨κ, hκ, D, hDanti, hD, hDlim, hDnull, hDconv, _⟩ :=
    C.exists_subsequence_decreasing_exceptional (fun o => (P o).conjugate) some none h.2.2
  have hJI : J ⊆ I none := by
    obtain ⟨n, hn⟩ := h.2.1.exists
    intro t ht
    exact (P none).subset (C.subset_domain none (hn ht).2)
  let E N := I none ∩ (D N ∪ (I none \ A))
  have hEA N : I none \ E N ⊆ A \ D N := by
    intro t ht
    constructor
    · by_contra hA
      exact ht.2 ⟨ht.1, Or.inr ⟨ht.1, hA⟩⟩
    · intro hD
      exact ht.2 ⟨ht.1, Or.inl hD⟩
  have hret N : J ⊆ I none \ E N := by
    intro t ht
    refine ⟨hJI ht, ?_⟩
    rintro ⟨_, hbad | hbad⟩
    · exact (hD N).2.2 ht |>.2 hbad
    · exact hbad.2 ((hD N).2.2 ht).1
  have hlim : Tendsto (fun N => volume (E N)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDlim (fun _ => bot_le)
    intro N
    calc
      _ ≤ volume (D N ∪ (I none \ A)) := measure_mono inter_subset_right
      _ ≤ volume (D N) + volume (I none \ A) := measure_union_le _ _
      _ = volume (D N) := by rw [h.1, add_zero]
  have hconv {K : Set ℝ}
      (hd : Tendsto (fun n => C.fDistanceWithin (some (κ n)) none
        (P (some (κ n))).conjugate (P none).conjugate K) atTop (𝓝 0)) :
      ConvergesWithin (fun o => P (o.map κ)) (C.reindex (Option.map κ)) K := by
    apply (convergesWithin_iff _ _ _).mpr
    refine ⟨h.1, ?_⟩
    simpa only [MetricFlow.Correspondence.fDistanceWithin_reindex, Option.map_some,
      Option.map_none] using hd
  have htail N : ConvergesWithin (fun o => P (o.map κ)) (C.reindex (Option.map κ))
      (I none \ E N) := by
    apply hconv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hDconv N)
      (fun _ => bot_le) (fun _ => MetricFlow.Correspondence.fDistanceWithin_mono_retained (hEA N))
  refine ⟨κ, hκ, E, ?_, (fun N => ⟨inter_subset_left, hret N⟩), hlim, ?_,
    hconv (h.2.2.comp hκ.tendsto_atTop), htail, ?_⟩
  · intro M N hMN
    exact inter_subset_inter_right _ (union_subset_union_left _ (hDanti hMN))
  · apply le_antisymm _ bot_le
    exact ge_of_tendsto hlim (Eventually.of_forall fun N => measure_mono (iInter_subset E N))
  · intro t ht
    obtain ⟨N, hN⟩ : ∃ N, t ∉ E N := by simpa only [mem_iInter, not_forall] using ht.2
    apply hconv
    have hsub : J ∪ {t} ⊆ A \ D N :=
      (union_subset (hret N) (singleton_subset_iff.mpr ⟨ht.1, hN⟩)).trans (hEA N)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hDconv N)
      (fun _ => bot_le) (fun _ => MetricFlow.Correspondence.fDistanceWithin_mono_retained hsub)
end Bamler.MetricFlowPair
