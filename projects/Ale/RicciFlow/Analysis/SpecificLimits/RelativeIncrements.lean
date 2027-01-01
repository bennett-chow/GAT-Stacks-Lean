/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Sequences with summable relative increments

A bound on each actual increment produces both an exponential norm bound and
convergence, with a quantitative tail. No uniform bound on the sequence or
prior convergence is an assumption.
-/

open Filter Finset
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E]

/-- Relative increment control with summable forcing gives the discrete
exponential norm estimate, linear in the accumulated forcing. -/
theorem norm_le_exp_sum_of_relative_increments_add {x : ℕ → E} {δ ε : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) (hε : ∀ n, 0 ≤ ε n)
    (hx : ∀ n, ‖x (n + 1) - x n‖ ≤ δ n * ‖x n‖ + ε n) (n : ℕ) :
    ‖x n‖ ≤ Real.exp (∑ i ∈ range n, δ i) * (‖x 0‖ + ∑ i ∈ range n, ε i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnorm : 0 ≤ ‖x 0‖ + ∑ i ∈ range n, ε i :=
      add_nonneg (norm_nonneg _) (sum_nonneg fun i _ => hε i)
    have hsum : 0 ≤ (∑ i ∈ range n, δ i) + δ n :=
      add_nonneg (sum_nonneg fun i _ => hδ i) (hδ n)
    have he : 1 ≤ Real.exp ((∑ i ∈ range n, δ i) + δ n) := Real.one_le_exp hsum
    have hgrow : ‖x (n + 1)‖ ≤ (1 + δ n) * ‖x n‖ + ε n := by
      have ht : ‖x (n + 1)‖ ≤ ‖x (n + 1) - x n‖ + ‖x n‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x (n + 1) - x n) (x n)
      linarith [hx n]
    calc
      ‖x (n + 1)‖ ≤ (1 + δ n) * ‖x n‖ + ε n := hgrow
      _ ≤ Real.exp (δ n) *
          (Real.exp (∑ i ∈ range n, δ i) * (‖x 0‖ + ∑ i ∈ range n, ε i)) + ε n := by
        apply add_le_add _ le_rfl
        apply mul_le_mul
        · linarith [Real.add_one_le_exp (δ n)]
        · exact ih
        · exact norm_nonneg _
        · exact (Real.exp_pos _).le
      _ ≤ Real.exp (∑ i ∈ range (n + 1), δ i) *
          (‖x 0‖ + ∑ i ∈ range (n + 1), ε i) := by
        rw [sum_range_succ, sum_range_succ]
        have heε := mul_le_mul_of_nonneg_right he (hε n)
        rw [Real.exp_add] at heε ⊢
        nlinarith

/-- Summable relative changes and summable forcing produce an actual limit,
with exponential norm control and an explicit error from both series tails. -/
theorem exists_limit_of_summable_relative_increments_add [CompleteSpace E]
    {x : ℕ → E} {δ ε : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hε : ∀ n, 0 ≤ ε n)
    (hsδ : Summable δ) (hsε : Summable ε)
    (hx : ∀ n, ‖x (n + 1) - x n‖ ≤ δ n * ‖x n‖ + ε n) :
    ∃ y : E, Tendsto x atTop (𝓝 y) ∧
      ‖y‖ ≤ Real.exp (∑' i, δ i) * (‖x 0‖ + ∑' i, ε i) ∧
      ∀ n, ‖x n - y‖ ≤
        (Real.exp (∑' i, δ i) * (‖x 0‖ + ∑' i, ε i)) * ∑' k, δ (n + k) +
          ∑' k, ε (n + k) := by
  let B := Real.exp (∑' i, δ i) * (‖x 0‖ + ∑' i, ε i)
  have hbound (n : ℕ) : ‖x n‖ ≤ B :=
    (norm_le_exp_sum_of_relative_increments_add hδ hε hx n).trans
      (mul_le_mul (Real.exp_le_exp.mpr (hsδ.sum_le_tsum (range n) (fun i _ => hδ i)))
        (add_le_add le_rfl (hsε.sum_le_tsum (range n) (fun i _ => hε i)))
        (add_nonneg (norm_nonneg _) (sum_nonneg fun i _ => hε i)) (Real.exp_pos _).le)
  have hdist (n : ℕ) : dist (x n) (x (n + 1)) ≤ B * δ n + ε n := by
    rw [dist_eq_norm, norm_sub_rev]
    exact (hx n).trans (add_le_add
      ((mul_le_mul_of_nonneg_left (hbound n) (hδ n)).trans_eq (mul_comm _ _)) le_rfl)
  have hs : Summable (fun n => B * δ n + ε n) := (hsδ.mul_left B).add hsε
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ hdist hs)
  refine ⟨y, hy, le_of_tendsto hy.norm (Filter.Eventually.of_forall hbound), ?_⟩
  intro n
  have h := dist_le_tsum_of_dist_le_of_tendsto _ hdist hs hy n
  have hd : Summable (fun k => B * δ (n + k)) := by
    simpa only [Function.comp_def] using
      (hsδ.comp_injective (add_right_injective n)).mul_left B
  have he : Summable (fun k => ε (n + k)) := by
    simpa only [Function.comp_def] using hsε.comp_injective (add_right_injective n)
  rw [hd.tsum_add he, tsum_mul_left] at h
  simpa only [dist_eq_norm, B] using h

/-- The homogeneous relative increment bound has no forcing term. -/
theorem norm_le_exp_sum_of_relative_increments {x : ℕ → E} {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 ≤ δ n) (hx : ∀ n, ‖x (n + 1) - x n‖ ≤ δ n * ‖x n‖) (n : ℕ) :
    ‖x n‖ ≤ Real.exp (∑ i ∈ range n, δ i) * ‖x 0‖ := by
  simpa using norm_le_exp_sum_of_relative_increments_add
    (x := x) (ε := fun _ => 0) hδ (fun _ => le_rfl)
    (fun n => by simpa using hx n) n

/-- Summable relative changes yield an actual limit with an exponential norm
bound and a summable-tail error estimate in the original norm. -/
theorem exists_limit_of_summable_relative_increments [CompleteSpace E]
    {x : ℕ → E} {δ : ℕ → ℝ} (hδ : ∀ n, 0 ≤ δ n) (hsum : Summable δ)
    (hx : ∀ n, ‖x (n + 1) - x n‖ ≤ δ n * ‖x n‖) :
    ∃ y : E, Tendsto x atTop (𝓝 y) ∧
      ‖y‖ ≤ Real.exp (∑' i, δ i) * ‖x 0‖ ∧
      ∀ n, ‖x n - y‖ ≤
        (Real.exp (∑' i, δ i) * ‖x 0‖) * ∑' k, δ (n + k) := by
  simpa using exists_limit_of_summable_relative_increments_add
    (x := x) (ε := fun _ => 0) hδ (fun _ => le_rfl) hsum summable_zero
    (fun n => by simpa using hx n)
