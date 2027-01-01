/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # The extended-real dichotomy used for canonical injectivity radii -/
set_option autoImplicit false
open Filter
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Sequences

/-- An extended nonnegative sequence either has a subsequence with a positive
real lower bound, or the original sequence tends to zero. Infinite terms are
allowed and are never converted to real numbers in this dichotomy. -/
theorem positive_lower_subsequence_or_tendsto_zero (q : ℕ → ℝ≥0∞) :
    (∃ r : ℝ, 0 < r ∧ ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ i, ENNReal.ofReal r ≤ q (f i)) ∨ Tendsto q atTop (𝓝 0) := by
  classical
  by_cases h : ∃ r : ℝ, 0 < r ∧ ∃ᶠ i in atTop, ENNReal.ofReal r ≤ q i
  · obtain ⟨r, hr, hfreq⟩ := h
    obtain ⟨f, hf, hbound⟩ := extraction_of_frequently_atTop hfreq
    exact Or.inl ⟨r, hr, f, hf, hbound⟩
  · right
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨b, hb0, hbε⟩ := exists_between hε
    have hbt : b ≠ ⊤ := ne_top_of_lt hbε
    have hbpos : 0 < b.toReal := ENNReal.toReal_pos (ne_of_gt hb0) hbt
    have hn : ¬ ∃ᶠ i in atTop, ENNReal.ofReal b.toReal ≤ q i :=
      fun hf => h ⟨b.toReal, hbpos, hf⟩
    filter_upwards [Filter.not_frequently.mp hn] with i hi
    rw [ENNReal.ofReal_toReal hbt] at hi
    exact (lt_of_not_ge hi).le.trans hbε.le

/-- Positive extended radii tending to zero have a strict subsequence of
finite positive real radii at most one. The returned real radii represent the
same original values and still tend to zero. -/
theorem finite_positive_subsequence_of_tendsto_zero
    (q : ℕ → ℝ≥0∞) (hq : ∀ i, 0 < q i) (hzero : Tendsto q atTop (𝓝 0)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ i, q (f i) ≠ ⊤ ∧ 0 < (q (f i)).toReal ∧ (q (f i)).toReal ≤ 1 ∧
        ENNReal.ofReal (q (f i)).toReal = q (f i)) ∧
      Tendsto (fun i => (q (f i)).toReal) atTop (𝓝 0) := by
  have hevent : ∀ᶠ i in atTop, q i < 1 :=
    hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  obtain ⟨f, hf, hbound⟩ := extraction_of_eventually_atTop hevent
  have hfinite (i : ℕ) : q (f i) ≠ ⊤ := ne_top_of_lt (hbound i)
  refine ⟨f, hf, ?_, (ENNReal.tendsto_toReal_zero_iff hfinite).mpr
    (hzero.comp hf.tendsto_atTop)⟩
  intro i
  refine ⟨hfinite i, ENNReal.toReal_pos (ne_of_gt (hq _)) (hfinite i), ?_,
    ENNReal.ofReal_toReal (hfinite i)⟩
  exact (ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (hbound i).le).trans_eq
    ENNReal.toReal_one

end RicciFlow.Analysis.Sequences
