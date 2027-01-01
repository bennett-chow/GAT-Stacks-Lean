/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-! Frozen-scale bounds for actual derivatives of scalar products. -/

/-- Bounds for every weighted derivative through order `n` give the binomial
product bound. The scale is fixed during differentiation; order zero is included,
so nonnegativity of the two bound constants follows from the hypotheses. -/
theorem norm_iteratedDeriv_mul_le_of_weighted_bounds {f g : ℝ → ℝ} {t τ A B : ℝ} (n : ℕ)
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) (hτ : 0 < τ)
    (hfb : ∀ i ≤ n, τ ^ i * ‖iteratedDeriv i f t‖ ≤ A)
    (hgb : ∀ i ≤ n, τ ^ i * ‖iteratedDeriv i g t‖ ≤ B) :
    τ ^ n * ‖iteratedDeriv n (fun s => f s * g s) t‖ ≤ 2 ^ n * A * B := by
  have hA : 0 ≤ A := (norm_nonneg (f t)).trans (by simpa using hfb 0 (Nat.zero_le n))
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      τ ^ n * ‖(n.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (n - i) g t‖ ≤
        (n.choose i : ℝ) * (A * B) := by
    have hin : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
    have hpow : τ ^ n = τ ^ i * τ ^ (n - i) := by rw [← pow_add, Nat.add_sub_of_le hin]
    rw [norm_mul, norm_mul, Real.norm_natCast]
    simp only [mul_assoc]
    calc
      τ ^ n * ((n.choose i : ℝ) * (‖iteratedDeriv i f t‖ *
          ‖iteratedDeriv (n - i) g t‖)) =
        (n.choose i : ℝ) * ((τ ^ i * ‖iteratedDeriv i f t‖) *
          (τ ^ (n - i) * ‖iteratedDeriv (n - i) g t‖)) := by rw [hpow]; ring
      _ ≤ (n.choose i : ℝ) * (A * B) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hfb i hin) (hgb (n - i) (Nat.sub_le _ _)) (by positivity) hA)
          (by positivity)
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    τ ^ n * ‖∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (n - i) g t‖ ≤
      τ ^ n * ∑ i ∈ Finset.range (n + 1),
        ‖(n.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (n - i) g t‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg hτ.le _)
    _ = ∑ i ∈ Finset.range (n + 1), τ ^ n *
        ‖(n.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (n - i) g t‖ := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) :=
      Finset.sum_le_sum hterm
    _ = 2 ^ n * A * B := by
      rw [← Finset.sum_mul]
      have hc : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [hc]
      ring
