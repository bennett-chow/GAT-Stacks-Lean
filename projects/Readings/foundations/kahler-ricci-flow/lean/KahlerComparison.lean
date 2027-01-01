/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # The determinant comparison for Kähler–Ricci flow

The ratio of determinants does not change with a common change of frame.
At a spatial maximum the real second derivative test orders the two Hermitian
matrices. We prove the determinant inequality from this order and apply it to
the time derivative in the scalar comparison argument.
-/

namespace RicciFlow.Geometry.KahlerComparison

open Matrix
open scoped ComplexOrder MatrixOrder

/-- Both determinants acquire the same factor under a change of complex frame. -/
-- BEGIN READER frame_ratio
theorem frame_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B P : Matrix ι ι ℂ) (hP : IsUnit P) :
    (Pᴴ * A * P).det / (Pᴴ * B * P).det = A.det / B.det := by
  have hp := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hn : P.det ≠ 0 := hp.ne_zero
  simp only [Matrix.det_mul, Matrix.det_conjTranspose]
  rw [mul_div_mul_right _ _ hn, mul_div_mul_left _ _ (star_ne_zero.mpr hn)]
-- END READER frame_ratio

/-- Diagonalize the nonnegative difference in a frame where the first form is the identity. -/
-- BEGIN READER one_add_det
theorem one_add_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    1 ≤ ‖(1 + C).det‖ := by
  let U := hC.isHermitian.eigenvectorUnitary
  let D := diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues : ι → ℂ)
  have hd : (1 + C).det = (1 + D).det := by
    conv_lhs => rw [hC.isHermitian.spectral_theorem]
    change (1 + Unitary.conjStarAlgAut ℂ _ U D).det = _
    rw [← map_one (Unitary.conjStarAlgAut ℂ _ U), ← map_add,
      Unitary.conjStarAlgAut_apply, Matrix.det_mul_comm, ← mul_assoc]
    simp
  have hs : (1 : Matrix ι ι ℂ) + D =
      diagonal (fun i => (1 : ℂ) + hC.isHermitian.eigenvalues i) := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  rw [hd, hs, Matrix.det_diagonal, norm_prod]
  apply Finset.one_le_prod₀
  intro i _
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by have := hC.eigenvalues_nonneg i; positivity)]
  exact le_add_of_nonneg_right (hC.eigenvalues_nonneg i)
-- END READER one_add_det

/-- Monotonicity for arbitrary positive definite A and positive semidefinite B − A. -/
-- BEGIN READER det_monotone
theorem det_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    ‖A.det‖ ≤ ‖B.det‖ := by
  obtain ⟨P, hP⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.posSemidef.nonneg
  change A = Pᴴ * P at hP
  have hunit : IsUnit P := by
    have ha := hA.isUnit
    rw [hP, Matrix.isUnit_iff_isUnit_det, det_mul] at ha
    exact (Matrix.isUnit_iff_isUnit_det P).mpr (isUnit_of_mul_isUnit_right ha)
  have hinv := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hunit)
  let C := (P⁻¹)ᴴ * (B - A) * P⁻¹
  have hc : C.PosSemidef := hBA.conjTranspose_mul_mul_same P⁻¹
  have heq : Pᴴ * (1 + C) * P = B := by
    have hl : Pᴴ * (P⁻¹)ᴴ = 1 := by rw [← conjTranspose_mul, hinv, conjTranspose_one]
    unfold C
    rw [mul_add, mul_one, add_mul, ← hP, ← mul_assoc, ← mul_assoc, hl, one_mul,
      mul_assoc, hinv, mul_one, add_sub_cancel]
  have hd : B.det = A.det * (1 + C).det := by
    rw [← heq, det_mul, det_mul, hP, det_mul, mul_right_comm]
  rw [hd, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_add_det hc)
-- END READER det_monotone

/-- The penalized time derivative is strictly negative at the proposed maximum. -/
-- BEGIN READER time_sign
theorem time_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hBA : (B - A).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    2 * Real.log (‖A.det‖ / ‖B.det‖) - ε < 0 := by
  have ha : 0 < ‖A.det‖ :=
    norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero
  have hab := det_monotone hA hBA
  have hb := ha.trans_le hab
  have hs := Real.log_nonpos (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hab)
  linarith
-- END READER time_sign

end RicciFlow.Geometry.KahlerComparison
