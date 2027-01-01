/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.Instances.Matrix

/-! Determinant differences on entry-bounded sets, including size zero. -/
noncomputable section
open Finset

namespace Matrix

/-- On each entry-bounded set, determinant differences are bounded by a fixed
constant times the sum of the entry differences. The bound includes size zero. -/
theorem exists_nonneg_det_sub_le_sum_entries (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : Matrix (Fin n) (Fin n) ℝ,
      (∀ a b, |A a b| ≤ R) → (∀ a b, |B a b| ≤ R) →
      |A.det - B.det| ≤ C * ∑ a, ∑ b, |A a b - B a b| := by
  let f : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ :=
    ⟨detRowAlternating.toMultilinearMap, continuous_id.matrix_det⟩
  let C : ℝ := ‖f‖ * n * R ^ (n - 1)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun A B hA hB => ?_⟩
  let a : Fin n → Fin n → ℝ := A
  let b : Fin n → Fin n → ℝ := B
  have hAnorm : ‖a‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro a
    exact (pi_norm_le_iff_of_nonneg hR).mpr fun b => by simpa only [Real.norm_eq_abs] using hA a b
  have hBnorm : ‖b‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro a
    exact (pi_norm_le_iff_of_nonneg hR).mpr fun b => by simpa only [Real.norm_eq_abs] using hB a b
  have hdelta : ‖a - b‖ ≤ ∑ a, ∑ b, |A a b - B a b| := by
    apply (pi_norm_le_iff_of_nonneg
      (sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg (A a b - B a b))).mpr
    intro a
    apply (pi_norm_le_iff_of_nonneg
      (sum_nonneg fun a _ => sum_nonneg fun b _ => abs_nonneg (A a b - B a b))).mpr
    intro b
    change |A a b - B a b| ≤ _
    exact (single_le_sum (fun b _ => abs_nonneg (A a b - B a b)) (mem_univ b)).trans
      (single_le_sum (fun a _ => sum_nonneg fun b _ => abs_nonneg (A a b - B a b)) (mem_univ a))
  have h := f.norm_image_sub_le a b
  change |A.det - B.det| ≤ ‖f‖ * Fintype.card (Fin n) *
    max ‖a‖ ‖b‖ ^ (Fintype.card (Fin n) - 1) * ‖a - b‖ at h
  simp only [Fintype.card_fin] at h
  apply h.trans
  apply mul_le_mul _ hdelta (norm_nonneg _) hC
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg f) (Nat.cast_nonneg n))
  exact pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg a)) (max_le hAnorm hBnorm) _

end Matrix

