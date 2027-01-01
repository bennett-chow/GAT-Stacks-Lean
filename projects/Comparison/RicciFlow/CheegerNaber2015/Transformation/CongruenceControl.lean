/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.ReferenceGram
import Mathlib.Analysis.Real.Sqrt

/-!
# Conditioning from a common reference measure

The same row matrix must take a nearly orthonormal family to a nearly
orthonormal family on the reference ball. The diagonal entries of `C * Cᵀ`
control all entries of `C`, which gives a uniform bound for the product of
matrix norms in the reference-to-observation Gram estimate.
-/

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator ENNReal NNReal

namespace Matrix

/-- Both row and column sums of a real matrix are controlled by the largest
row length. In the row-sum operator norm this bounds the condition factor
of a congruence using the Gram matrix of its rows. -/
theorem opNorm_mul_transpose_opNorm_le (k : ℕ) (C : Matrix (Fin k) (Fin k) ℝ) :
    ‖C‖ * ‖Cᵀ‖ ≤ (k : ℝ) ^ 2 * ‖C * Cᵀ‖ := by
  let L := Real.sqrt ‖C * Cᵀ‖
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have he (a b : Fin k) : ‖C a b‖ ≤ L := by
    have hdiag : (C * Cᵀ) a a = ∑ j, (C a j) ^ 2 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    have hentry := enorm_entry_le_opEnorm (C * Cᵀ) a a
    have hd := ENNReal.toReal_mono (by simp) hentry
    simp only [toReal_enorm, Real.norm_eq_abs, hdiag,
      abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg (C a j))] at hd
    have hsq := (Finset.single_le_sum (f := fun j => (C a j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ b)).trans hd
    exact (Real.le_sqrt (norm_nonneg _) (norm_nonneg _)).mpr (by simpa [Real.norm_eq_abs] using hsq)
  have hnorm (A : Matrix (Fin k) (Fin k) ℝ) (hA : ∀ a b, ‖A a b‖ ≤ L) : ‖A‖ ≤ k * L := by
    let l : ℝ≥0 := ⟨L, hL⟩
    have hb : ‖A‖₊ ≤ k * l := by
      rw [linfty_opNNNorm_def]
      apply Finset.sup_le
      intro a _
      calc
        _ ≤ ∑ _b : Fin k, l := Finset.sum_le_sum fun b _ => hA a b
        _ = _ := by simp [nsmul_eq_mul]
    exact_mod_cast hb
  have hm := mul_le_mul (hnorm C he) (hnorm Cᵀ fun a b => he b a) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) hL)
  have hs : L ^ 2 = ‖C * Cᵀ‖ := Real.sq_sqrt (norm_nonneg _)
  calc
    _ ≤ _ := hm
    _ = (k : ℝ) ^ 2 * L ^ 2 := by ring
    _ = _ := by rw [hs]

/-- Two mean Gram errors about the identity bound the size of the coordinate
change itself. The field can be singular at some points and the matrix `C`
can be singular. -/
theorem opNorm_product_le_of_reference_errors {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ)
    (H : X → Matrix (Fin k) (Fin k) ℝ) {η θ : ℝ} (hη : 0 ≤ η) (hθ : 0 ≤ θ)
    (hsmall : (k : ℝ) ^ 2 * η ≤ 1 / 2)
    (hH : (∫⁻ x, ‖H x - 1‖ₑ ∂ν) ≤ ENNReal.ofReal η)
    (hG : (∫⁻ x, ‖C * H x * Cᵀ - 1‖ₑ ∂ν) ≤ ENNReal.ofReal θ)
    (hm : AEMeasurable (fun x => ‖C * H x * Cᵀ - 1‖ₑ) ν) :
    ‖C‖ * ‖Cᵀ‖ ≤ 2 * (k : ℝ) ^ 2 * (1 + θ) := by
  by_cases hk : k = 0
  · subst k
    have hz : C = 0 := Subsingleton.elim _ _
    simp [hz]
  have : NeZero k := ⟨hk⟩
  let B := ‖C‖ₑ * ‖Cᵀ‖ₑ
  let G := fun x => C * H x * Cᵀ
  have hpt (x : X) : ‖C * Cᵀ - 1‖ₑ ≤ ‖G x - 1‖ₑ + B * ‖H x - 1‖ₑ := by
    have hdiff := enorm_congruence_sub_le C (H x) 1
    simp only [mul_one] at hdiff
    calc
      _ = ‖(G x - 1) + -(G x - C * Cᵀ)‖ₑ := by congr 1; abel
      _ ≤ ‖G x - 1‖ₑ + ‖-(G x - C * Cᵀ)‖ₑ := by
        simp only [enorm_eq_nnnorm, ← ENNReal.coe_add, ENNReal.coe_le_coe]
        exact nnnorm_add_le _ _
      _ ≤ _ := by rw [enorm_neg]; exact add_le_add le_rfl hdiff
  have hb : ‖C * Cᵀ - 1‖ₑ ≤ ENNReal.ofReal θ + B * ENNReal.ofReal η := calc
    _ = ∫⁻ _ : X, ‖C * Cᵀ - 1‖ₑ ∂ν := by simp
    _ ≤ ∫⁻ x, ‖G x - 1‖ₑ + B * ‖H x - 1‖ₑ ∂ν := lintegral_mono hpt
    _ = (∫⁻ x, ‖G x - 1‖ₑ ∂ν) + B * ∫⁻ x, ‖H x - 1‖ₑ ∂ν := by
      rw [lintegral_add_left' hm, lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) (by simp))]
    _ ≤ _ := add_le_add hG (mul_le_mul_right hH _)
  have hfin : B ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top⟩) hb
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hη, ENNReal.toReal_ofReal hθ,
    toReal_enorm] at hreal
  simp only [B, ENNReal.toReal_mul, toReal_enorm] at hreal
  have hone : ‖C * Cᵀ‖ ≤ 1 + ‖C * Cᵀ - 1‖ := by
    have h := norm_add_le (C * Cᵀ - 1) 1
    rwa [sub_add_cancel, norm_one, add_comm] at h
  have hnorm := (opNorm_mul_transpose_opNorm_le k C).trans
    (mul_le_mul_of_nonneg_left (hone.trans (add_le_add_right hreal 1)) (sq_nonneg _))
  have hpos : 0 ≤ ‖C‖ * ‖Cᵀ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hsmall hpos]

end Matrix
