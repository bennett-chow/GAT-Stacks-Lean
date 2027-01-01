/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentCommonTime
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit

/-! A single retained negative time can avoid every exceptional source time.
This uses the genuine native Lemma 6.3 exceptional sets, including after the
source-dependent parabolic clocks in journal Theorem 6.24. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Select one time in any negative interval, retaining native convergence and
avoiding countably many prescribed null sets. No timewise convergence is
assumed by the caller. -/
theorem exists_negative_retained_time_avoiding_null
    {I : Option ℕ → Set ℝ} {A : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : (I none).OrdConnected) (h : ConvergesWithinOnCompacts P C ∅)
    (bad : ℕ → Set ℝ) (hbad : ∀ n, volume (bad n) = 0)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) (hwin : Ioo a b ⊆ I none) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ t : ℝ, t ∈ Ioo a b ∧ t < 0 ∧
      (∀ n, t ∉ bad n) ∧
      ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ)) {t} := by
  obtain ⟨κ, hκ, E, -, -, -, hE, -, -, ht⟩ := h.exists_subsequence_timewise hI
  have hn : volume ((⋂ n, E n) ∪ ⋃ n, bad n) = 0 :=
    measure_union_null hE (measure_iUnion_null hbad)
  have hex : (Ioo a b \ ((⋂ n, E n) ∪ ⋃ n, bad n)).Nonempty := by
    apply nonempty_of_measure_ne_zero
    rw [measure_sdiff_null hn, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  obtain ⟨t, htab, havoid⟩ := hex
  refine ⟨κ, hκ, t, htab, htab.2.trans_le hb, ?_, ?_⟩
  · intro n hn
    exact havoid (Or.inr (mem_iUnion.mpr ⟨n, hn⟩))
  · simpa only [empty_union] using ht t ⟨hwin htab, fun he => havoid (Or.inl he)⟩

/-- Exceptional old times remain null after their own genuine parabolic
clocks. Outside this null set every actual new time comes from a good old
time; the claim is made only on the rescaled ambient domain. -/
theorem parabolic_good_time_of_avoiding_bad
    {I good : Set ℝ} {c : ℝ≥0} [NeZero c] {shift t : ℝ}
    (ht : t ∈ parabolicTimes I c shift)
    (havoid : t ∉ parabolicTimes (I \ good) c shift) :
    (t-shift) / (c : ℝ)^2 ∈ good := by
  exact Classical.byContradiction (fun h => havoid ⟨ht, h⟩)

/-- Native compact-time convergence has a retained time where all rescaled
source slices that exist are good in the original clocks. This permits one
common time to avoid a countable collection of nonsmooth source slices. -/
theorem exists_negative_retained_parabolic_good_time
    {I : Option ℕ → Set ℝ} {A : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hI : (I none).OrdConnected) (h : ConvergesWithinOnCompacts P C ∅)
    (old good : ℕ → Set ℝ) (c : ℕ → ℝ≥0) [∀ n, NeZero (c n)] (shift : ℕ → ℝ)
    (hgood : ∀ n, volume (old n \ good n) = 0)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0) (hwin : Ioo a b ⊆ I none) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ t : ℝ, t ∈ Ioo a b ∧ t < 0 ∧
      (∀ n, t ∈ parabolicTimes (old n) (c n) (shift n) →
        (t-shift n) / (c n : ℝ)^2 ∈ good n) ∧
      ConvergesWithinOnCompacts (fun o => P (o.map κ)) (C.reindex (Option.map κ)) {t} := by
  obtain ⟨κ, hκ, t, htab, ht, havoid, hc⟩ := exists_negative_retained_time_avoiding_null P C hI h
    (fun n => parabolicTimes (old n \ good n) (c n) (shift n))
    (fun n => volume_parabolicTimes_eq_zero (c := c n) (t₀ := shift n) (hgood n)) hab hb hwin
  exact ⟨κ, hκ, t, htab, ht,
    fun n hn => parabolic_good_time_of_avoiding_bad hn (havoid n), hc⟩

end RicciFlow.VolumeDichotomy
