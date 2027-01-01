/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Smoothness of solutions of a scalar linear equation -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis

theorem contDiffOn_of_hasDerivAt_mul {U : Set ℝ} (hU : IsOpen U)
    {f a : ℝ → ℝ} (ha : ContDiffOn ℝ ∞ a U)
    (hf : ∀ t ∈ U, HasDerivAt f (a t * f t) t) : ContDiffOn ℝ ∞ f U := by
  have hdiff : DifferentiableOn ℝ f U :=
    fun t ht => (hf t ht).differentiableAt.differentiableWithinAt
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨hdiff, by simp, ?_⟩
    exact ((ha.of_le (by simp) : ContDiffOn ℝ (n : ℕ∞ω) a U).mul ih).congr
      (fun t ht => (hf t ht).deriv)

end RicciFlow.Analysis
