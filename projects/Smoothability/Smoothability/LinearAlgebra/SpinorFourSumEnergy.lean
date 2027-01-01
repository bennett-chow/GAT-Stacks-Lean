/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinHermitian
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The literal original Hermitian energy of four spinors -/
public section
noncomputable section
namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

/-- The exact dimension-four Cauchy--Schwarz estimate uses only original complex
coordinate norms; it installs no inner-product norm on the Pi spinor model. -/
theorem spinorHermitian_sum_four_le (u : Fin 4 → S) :
    (spinorHermitian (∑ i, u i) (∑ i, u i)).re ≤
      4 * ∑ i : Fin 4, (spinorHermitian (u i) (u i)).re := by
  simp only [spinorHermitian_self, Complex.ofReal_re, Finset.sum_apply]
  have hj (j : Fin 4) : Complex.normSq (∑ i, u i j) ≤
      4 * ∑ i : Fin 4, Complex.normSq (u i j) := by
    rw [Complex.normSq_eq_norm_sq]
    calc
      ‖∑ i : Fin 4, u i j‖ ^ 2 ≤ (∑ i : Fin 4, ‖u i j‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))).2
          (norm_sum_le _ _)
      _ ≤ 4 * ∑ i : Fin 4, Complex.normSq (u i j) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
          (fun _ => (1 : ℝ)) (fun i => ‖u i j‖)
        simpa [Complex.normSq_eq_norm_sq] using h
  calc
    (∑ j : Fin 4, Complex.normSq (∑ i : Fin 4, u i j)) ≤
        ∑ j : Fin 4, 4 * ∑ i : Fin 4, Complex.normSq (u i j) :=
      Finset.sum_le_sum (fun j _ => hj j)
    _ = 4 * ∑ i : Fin 4, ∑ j : Fin 4, Complex.normSq (u i j) := by
      rw [← Finset.mul_sum, Finset.sum_comm]

end Smoothability.PositiveCliffordQuaternionic
