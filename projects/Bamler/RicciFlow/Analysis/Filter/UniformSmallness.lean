/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity
/-! # Uniform smallness from sequential vanishing
No topology on the parameter space is needed: a contradiction sequence converts
preservation of vanishing ENNReal values into a uniform positive tolerance.
-/
open Filter
open scoped ENNReal Topology
namespace ENNReal
/-- If every sequence on which `f` vanishes also makes `g` vanish, then small
values of `f` force uniformly small values of `g`. -/
theorem exists_pos_bound_of_sequence_tendsto_zero
    {X : Type*} (f g : X → ℝ≥0∞)
    (hseq : ∀ x : ℕ → X, Tendsto (fun n => f (x n)) atTop (𝓝 0) →
      Tendsto (fun n => g (x n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, f x ≤ ENNReal.ofReal δ → g x < ENNReal.ofReal ε := by
  by_contra h
  push Not at h
  have hx : ∀ n : ℕ, ∃ x : X, f x ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      ENNReal.ofReal ε ≤ g x := fun n => h (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hf hg using hx
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hf0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) hf
  obtain ⟨n, hn⟩ := ((hseq x hf0).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact not_le_of_gt hn (hg n)

end ENNReal
