/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Finite weighted L2 bounds without cardinality loss -/

namespace Real
private theorem euclidean_norm_eq_sqrt_sum_sq {α : Type*} [Fintype α] (a : α → ℝ) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ α)‖ = Real.sqrt (∑ j, (a j)^2) := by
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 a), Real.sqrt_sq (norm_nonneg _)]

/-- Minkowski converts pointwise weighted estimates into the full finite L2
estimate, with no factor depending on either finite index type. -/
theorem sqrt_sum_sq_le_weighted {α ι : Type*} [Fintype α] [Fintype ι]
    (c : α → ℝ) (b d : ι → α → ℝ) (w : ι → ℝ) {δ k : ℝ}
    (hc : ∀ j, 0 ≤ c j) (hb : ∀ i j, 0 ≤ b i j) (hd : ∀ i j, 0 ≤ d i j)
    (hw : ∀ i, 0 ≤ w i) (hδ : 0 ≤ δ) (hk : 0 ≤ k)
    (h : ∀ j, c j ≤ k * ((∑ i, w i * b i j) + δ * ∑ i, d i j)) :
    Real.sqrt (∑ j, (c j)^2) ≤
      k * ((∑ i, w i * Real.sqrt (∑ j, (b i j)^2)) +
        δ * ∑ i, Real.sqrt (∑ j, (d i j)^2)) := by
  let B (i : ι) : EuclideanSpace ℝ α := WithLp.toLp 2 (b i)
  let D (i : ι) : EuclideanSpace ℝ α := WithLp.toLp 2 (d i)
  let Z : EuclideanSpace ℝ α := (∑ i, w i • B i) + δ • ∑ i, D i
  have hZ (j : α) : Z j = (∑ i, w i * b i j) + δ * ∑ i, d i j := by
    simp [Z, B, D, PiLp.add_apply, PiLp.smul_apply]
  have hZ0 (j : α) : 0 ≤ Z j := by
    rw [hZ]
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hb i j))
      (mul_nonneg hδ (Finset.sum_nonneg fun i _ => hd i j))
  have hCZ : ‖(WithLp.toLp 2 c : EuclideanSpace ℝ α)‖ ≤ k * ‖Z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mp
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_pow]
    exact (sq_le_sq₀ (hc j) (mul_nonneg hk (hZ0 j))).mpr (by simpa only [hZ] using h j)
  have hnorm : ‖Z‖ ≤ (∑ i, w i * ‖B i‖) + δ * ∑ i, ‖D i‖ := by
    calc
      _ ≤ ‖∑ i, w i • B i‖ + ‖δ • ∑ i, D i‖ := norm_add_le _ _
      _ ≤ (∑ i, ‖w i • B i‖) + δ * ∑ i, ‖D i‖ := by
        apply add_le_add (norm_sum_le _ _)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hδ
      _ = _ := by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
  have hh := hCZ.trans (mul_le_mul_of_nonneg_left hnorm hk)
  simpa only [B, D, euclidean_norm_eq_sqrt_sum_sq] using hh

end Real
