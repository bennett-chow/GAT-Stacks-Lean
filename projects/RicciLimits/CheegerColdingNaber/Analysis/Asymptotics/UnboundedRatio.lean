/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-! Unbounded weighted growth supplies positive, diverging normalization scales
and vanishing reciprocal growth ratios. No topology on the source is needed. -/
open Filter
open scoped Topology

/-- Failure of a uniform weighted bound, with weight at least one, supplies a
sequence along which the values diverge and the reciprocal weighted ratio vanishes. -/
theorem exists_sequence_of_unbounded_weighted_ratio
    {X : Type*} (f w : X → ℝ) (hw : ∀ x, 1 ≤ w x)
    (hunbounded : ¬ ∃ C : ℝ, ∀ x, f x ≤ C * w x) :
    ∃ p : ℕ → X, (∀ i, 0 < f (p i)) ∧ Tendsto (fun i => f (p i)) atTop atTop ∧
      Tendsto (fun i => w (p i) / f (p i)) atTop (𝓝 0) := by
  classical
  have hex : ∀ i : ℕ, ∃ x : X, ((i : ℝ) + 1) * w x < f x := by
    intro i
    by_contra h
    push Not at h
    exact hunbounded ⟨(i : ℝ) + 1, h⟩
  choose p hp using hex
  have hsmall (i : ℕ) : (i : ℝ) + 1 < f (p i) := by
    have hh := mul_le_mul_of_nonneg_left (hw (p i))
      (show (0 : ℝ) ≤ (i : ℝ) + 1 by positivity)
    simpa only [mul_one] using hh.trans_lt (hp i)
  have hpos (i : ℕ) : 0 < f (p i) := lt_trans (by positivity) (hsmall i)
  have hbase : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  refine ⟨p, hpos, tendsto_atTop_mono (fun i => (hsmall i).le) hbase, ?_⟩
  apply squeeze_zero (fun i => div_nonneg (zero_le_one.trans (hw (p i))) (hpos i).le)
    (fun i => (show w (p i) / f (p i) ≤ 1 / ((i : ℝ) + 1) by
      apply (div_le_div_iff₀ (hpos i) (by positivity)).mpr
      simpa only [one_mul, mul_one, mul_comm] using (hp i).le))
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hbase
