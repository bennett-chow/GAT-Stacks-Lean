/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.GramBounds
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Metric bounds for a matrix perturbation of a finite vector family. -/
noncomputable section
open Finset
open scoped Matrix.Norms.Operator
namespace Matrix
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem row_norm_le (A : Matrix ι ι ℝ)
    (v : ι → V) {L : ℝ} (hL : ∀ j, ‖v j‖ ≤ L) (i : ι) :
    ‖∑ j, A i j • v j‖ ≤ ‖A‖ * L := by
  have hL0 : 0 ≤ L := (norm_nonneg (v i)).trans (hL i)
  calc
    _ ≤ ∑ j, ‖A i j • v j‖ := norm_sum_le _ _
    _ = ∑ j, ‖A i j‖ * ‖v j‖ := by simp only [norm_smul]
    _ ≤ ∑ j, ‖A i j‖ * L := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hL j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖) * L := (sum_mul _ _ _).symm
    _ ≤ ‖A‖ * L := mul_le_mul_of_nonneg_right (sum_norm_row_le_linfty_opNorm A i) hL0

private theorem row_sub_self (A : Matrix ι ι ℝ)
    (v : ι → V) (i : ι) :
    (∑ j, A i j • v j) - v i = ∑ j, (A - 1) i j • v j := by
  simp [Matrix.sub_apply, Matrix.one_apply, sub_smul, sum_sub_distrib]

/-- The canonical operator norm controls a near-identity change of all vectors
and their pairings, without requiring an independent or orthonormal family. -/
theorem row_norm_and_pairing_error_le_of_sub_one
    (A : Matrix ι ι ℝ) (v : ι → V) {δ L : ℝ}
    (hA : ‖A - 1‖ ≤ δ) (hL : ∀ j, ‖v j‖ ≤ L) :
    (∀ i, ‖∑ j, A i j • v j‖ ≤ (1 + δ) * L) ∧
    ∀ i j, |inner ℝ (∑ a, A i a • v a) (∑ b, A j b • v b) -
      inner ℝ (v i) (v j)| ≤ δ * (2 + δ) * L ^ 2 := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hA
  have hn (i : ι) : ‖A‖ ≤ 1 + δ := by
    let : Nonempty ι := ⟨i⟩
    calc
      _ = ‖(A - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖A - 1‖ + ‖(1 : Matrix ι ι ℝ)‖ := norm_add_le _ _
      _ ≤ 1 + δ := by rw [norm_one]; linarith
  have hrow (i : ι) : ‖∑ j, A i j • v j‖ ≤ (1 + δ) * L :=
    (row_norm_le A v hL i).trans (mul_le_mul_of_nonneg_right (hn i)
      ((norm_nonneg (v i)).trans (hL i)))
  have hdiff (i : ι) : ‖(∑ j, A i j • v j) - v i‖ ≤ δ * L := by
    rw [row_sub_self]
    exact (row_norm_le (A - 1) v hL i).trans
      (mul_le_mul_of_nonneg_right hA ((norm_nonneg (v i)).trans (hL i)))
  refine ⟨hrow, ?_⟩
  intro i j
  have hL0 : 0 ≤ L := (norm_nonneg (v i)).trans (hL i)
  have he : inner ℝ (∑ a, A i a • v a) (∑ b, A j b • v b) - inner ℝ (v i) (v j) =
      inner ℝ ((∑ a, A i a • v a) - v i) (∑ b, A j b • v b) +
      inner ℝ (v i) ((∑ b, A j b • v b) - v j) := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [he]
  calc
    _ ≤ |inner ℝ ((∑ a, A i a • v a) - v i) (∑ b, A j b • v b)| +
        |inner ℝ (v i) ((∑ b, A j b • v b) - v j)| := abs_add_le _ _
    _ ≤ ‖(∑ a, A i a • v a) - v i‖ * ‖∑ b, A j b • v b‖ +
        ‖v i‖ * ‖(∑ b, A j b • v b) - v j‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (δ * L) * ((1 + δ) * L) + L * (δ * L) := add_le_add
      (mul_le_mul (hdiff i) (hrow j) (norm_nonneg _) (by positivity))
      (mul_le_mul (hL i) (hdiff j) (norm_nonneg _) hL0)
    _ = _ := by ring
end Matrix
