/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Order.OneSidedSequence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Closure by decreasing real sequences
The time domain of Bamler's future completion contains the limits of decreasing
sequences of old times, including constant sequences. This differs from ordinary
topological closure: the right endpoint of an open interval is not added.
-/
open Set Filter
open scoped Topology
namespace Set
/-- Limits of decreasing sequences of points of a real set. -/
def rightLimitClosure (I : Set ℝ) : Set ℝ :=
  {s | ∃ u : ℕ → ℝ, (∀ n, u n ∈ I) ∧ Antitone u ∧
    (∀ n, s ≤ u n) ∧ Tendsto u atTop (𝓝 s)}
/-- A right limit has a point of the set in every right half-open interval. -/
theorem mem_rightLimitClosure_iff {I : Set ℝ} {s : ℝ} :
    s ∈ rightLimitClosure I ↔ ∀ ε > 0, ∃ t ∈ I, s ≤ t ∧ t < s + ε := by
  constructor
  · rintro ⟨u, hu, _, _, ht⟩ ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 (s + ε) (by linarith)).exists
    exact ⟨u n, hu n, ‹∀ n, s ≤ u n› n, hn⟩
  · intro h
    by_cases hs : s ∈ I
    · exact ⟨fun _ => s, fun _ => hs, antitone_const, fun _ => le_rfl,
        tendsto_const_nhds⟩
    · have hex : ∀ n : ℕ, ∃ t ∈ I, s ≤ t ∧ t < s + 1 / ((n : ℝ) + 1) :=
        fun n => h _ (by positivity)
      choose u hu hul hub using hex
      have hut : Tendsto u atTop (𝓝 s) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun _ : ℕ => s) (h := fun n : ℕ => s + 1 / ((n : ℝ) + 1))
          tendsto_const_nhds
        · simpa using (tendsto_const_nhds (x := s)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        · exact hul
        · exact fun n => (hub n).le
      have hgt : ∀ n, s < u n := by
        intro n
        exact lt_of_le_of_ne (hul n) (fun he => hs (he ▸ hu n))
      obtain ⟨φ, hφ, hφu⟩ := hut.exists_strictAnti_subsequence_of_forall_gt hgt
      exact ⟨u ∘ φ, fun n => hu (φ n), hφu.antitone, fun n => hul (φ n),
        hut.comp hφ.tendsto_atTop⟩
end Set

namespace Set
/-- Every old point is a right limit, witnessed by a constant sequence. -/
theorem subset_rightLimitClosure (I : Set ℝ) : I ⊆ rightLimitClosure I := by
  intro s hs
  exact mem_rightLimitClosure_iff.mpr (fun ε hε => ⟨s, hs, le_rfl, by linarith⟩)
/-- Enlarging a time set enlarges its right-limit closure. -/
theorem rightLimitClosure_mono {I J : Set ℝ} (h : I ⊆ J) :
    rightLimitClosure I ⊆ rightLimitClosure J := by
  intro s hs
  rcases hs with ⟨u, hu, ha, hl, ht⟩
  exact ⟨u, fun n => h (hu n), ha, hl, ht⟩
/-- Every right limit is an ordinary topological limit. -/
theorem rightLimitClosure_subset_closure (I : Set ℝ) :
    rightLimitClosure I ⊆ closure I := by
  rintro s ⟨u, hu, _, _, ht⟩
  exact mem_closure_iff_seq_limit.mpr ⟨u, hu, ht⟩
/-- Adding right limits twice adds no further points. -/
theorem rightLimitClosure_idem (I : Set ℝ) :
    rightLimitClosure (rightLimitClosure I) = rightLimitClosure I := by
  apply Subset.antisymm
  · intro s hs
    apply mem_rightLimitClosure_iff.mpr
    intro ε hε
    obtain ⟨t, ht, hst, htε⟩ := mem_rightLimitClosure_iff.mp hs (ε / 2) (by linarith)
    obtain ⟨u, hu, htu, huε⟩ := mem_rightLimitClosure_iff.mp ht (ε / 2) (by linarith)
    exact ⟨u, hu, hst.trans htu, by linarith⟩
  · exact subset_rightLimitClosure _
/-- A closed set already contains all its right limits. -/
theorem _root_.IsClosed.rightLimitClosure_eq {I : Set ℝ} (h : IsClosed I) :
    rightLimitClosure I = I :=
  Subset.antisymm (by simpa only [h.closure_eq] using rightLimitClosure_subset_closure I)
    (subset_rightLimitClosure I)
/-- Every newly added point is approached by a strictly decreasing sequence of old points. -/
theorem exists_strictAnti_seq_of_mem_rightLimitClosure {I : Set ℝ} {s : ℝ}
    (hs : s ∈ rightLimitClosure I) (hne : s ∉ I) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ I) ∧ StrictAnti u ∧
      (∀ n, s < u n) ∧ Tendsto u atTop (𝓝 s) := by
  rcases hs with ⟨u, hu, _, hl, ht⟩
  have hlt : ∀ n, s < u n := fun n =>
    lt_of_le_of_ne (hl n) (fun he => hne (he ▸ hu n))
  obtain ⟨φ, hφ, hφu⟩ := ht.exists_strictAnti_subsequence_of_forall_gt hlt
  exact ⟨u ∘ φ, fun n => hu (φ n), hφu, fun n => hlt (φ n),
    ht.comp hφ.tendsto_atTop⟩
/-- An open interval gains its left endpoint, and retains its excluded right endpoint. -/
theorem rightLimitClosure_Ioo {a b : ℝ} (hab : a < b) :
    rightLimitClosure (Ioo a b) = Ico a b := by
  ext s
  constructor
  · intro hs
    have hcl := rightLimitClosure_subset_closure _ hs
    rw [closure_Ioo hab.ne] at hcl
    obtain ⟨t, ht, hst, _⟩ := mem_rightLimitClosure_iff.mp hs 1 zero_lt_one
    exact ⟨hcl.1, hst.trans_lt ht.2⟩
  · intro hs
    apply mem_rightLimitClosure_iff.mpr
    intro ε hε
    obtain ⟨t, hst, ht⟩ := exists_between (lt_min hs.2 (by linarith : s < s + ε))
    exact ⟨t, ⟨hs.1.trans_lt hst, ht.trans_le (min_le_left _ _)⟩,
      hst.le, ht.trans_le (min_le_right _ _)⟩
/-- An open right half-line gains its finite endpoint. -/
theorem rightLimitClosure_Ioi (a : ℝ) :
    rightLimitClosure (Ioi a) = Ici a := by
  ext s
  constructor
  · intro hs
    have hcl := rightLimitClosure_subset_closure _ hs
    simpa only [closure_Ioi] using hcl
  · intro hs
    apply mem_rightLimitClosure_iff.mpr
    intro ε hε
    change a ≤ s at hs
    exact ⟨s + ε / 2, by change a < _; linarith, by linarith, by linarith⟩
end Set
