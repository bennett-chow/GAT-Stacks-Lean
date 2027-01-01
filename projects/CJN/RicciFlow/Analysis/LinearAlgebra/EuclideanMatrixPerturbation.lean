/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.LinearAlgebra.MatrixRowPerturbation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Dimension-explicit Euclidean bounds for the infinity operator matrix norm. -/

noncomputable section
open Finset WithLp
open scoped Matrix.Norms.Operator

namespace Matrix

/-- A dimension-explicit comparison from the infinity operator norm to the
Euclidean norm of a matrix-vector product, including the empty index set. -/
theorem norm_toLp_mulVec_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) :
    ‖toLp 2 (A *ᵥ v)‖ ≤ (k : ℝ) * ‖A‖ * ‖toLp 2 v‖ := by
  have hsum (w : Fin k → ℝ) : ‖toLp 2 w‖ ≤ ∑ i, ‖w i‖ := by
    rw [EuclideanSpace.norm_eq]
    exact (Real.sqrt_le_left (sum_nonneg fun _ _ => norm_nonneg _)).2
      (sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _)
  have hrow (i : Fin k) : ‖(A *ᵥ v) i‖ ≤ ‖A‖ * ‖toLp 2 v‖ := by
    calc
      _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
      _ = ∑ j, ‖A i j‖ * ‖v j‖ := by simp only [norm_mul]
      _ ≤ ∑ j, ‖A i j‖ * ‖toLp 2 v‖ := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (toLp 2 v) j) (norm_nonneg _)
      _ = (∑ j, ‖A i j‖) * ‖toLp 2 v‖ := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sum_norm_row_le_linfty_opNorm A i) (norm_nonneg _)
  calc
    _ ≤ ∑ i, ‖(A *ᵥ v) i‖ := hsum _
    _ ≤ ∑ _i : Fin k, ‖A‖ * ‖toLp 2 v‖ := sum_le_sum fun i _ => hrow i
    _ = _ := by simp [mul_assoc]

/-- Near-identity perturbations preserve the leading coefficient one in the
Euclidean operator estimate; no inverse or triangularity is needed. -/
theorem norm_toLp_mulVec_le_of_sub_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (v : Fin k → ℝ) {δ : ℝ} (hA : ‖A - 1‖ ≤ δ) :
    ‖toLp 2 (A *ᵥ v)‖ ≤ (1 + (k : ℝ) * δ) * ‖toLp 2 v‖ := by
  have hm := norm_toLp_mulVec_le (A - 1) v
  have he : A *ᵥ v = v + (A - 1) *ᵥ v := by simp [sub_mulVec]
  rw [he, toLp_add]
  calc
    _ ≤ ‖toLp 2 v‖ + ‖toLp 2 ((A - 1) *ᵥ v)‖ := norm_add_le _ _
    _ ≤ ‖toLp 2 v‖ + (k : ℝ) * ‖A - 1‖ * ‖toLp 2 v‖ :=
      add_le_add le_rfl hm
    _ ≤ ‖toLp 2 v‖ + (k : ℝ) * δ * ‖toLp 2 v‖ := by gcongr
    _ = _ := by ring

end Matrix
