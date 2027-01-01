/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity

/-! # A lower bound for the determinant of a pulled back Hermitian form

The pinned build cannot import the workspace RicciFlow library. The next two
lemmas are private copies from
`lean/RicciFlow/Geometry/Metric/Kahler/KahlerComparison.lean` by the
Ricci Flow Stacks Project contributors. Only their visibility has changed.
-/

noncomputable section

namespace MMPCheck

open Matrix
open scoped ComplexOrder MatrixOrder

/-- Diagonalize the nonnegative difference in a frame where the first form is the identity. -/
-- BEGIN READER one_add_det
private theorem one_add_det {ι : Type*} [Fintype ι] [DecidableEq ι]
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
private theorem det_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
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

/-- A fixed linear projection gives a squared determinant lower bound.
The projected derivative may be singular, in which case the bound is zero. -/
theorem gram_comparison {d m : ℕ} (D : Matrix (Fin m) (Fin d) ℂ)
    (L : Matrix (Fin d) (Fin m) ℂ) {H : Matrix (Fin m) (Fin m) ℂ}
    (hp : H.PosDef) {c : ℝ} (hc : 0 < c) (hb : (H - (c : ℂ) • (Lᴴ * L)).PosSemidef) :
    c ^ d * ‖(L * D).det‖ ^ 2 ≤ (Dᴴ * H * D).det.re := by
  let A := (c : ℂ) • ((L * D)ᴴ * (L * D))
  have ha : A.PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self (L * D)).smul (Complex.zero_le_real.mpr hc.le)
  have hdiff : (Dᴴ * H * D - A).PosSemidef := by
    simpa only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc] using hb.conjTranspose_mul_mul_same D
  have hdet : ‖A.det‖ = c ^ d * ‖(L * D).det‖ ^ 2 := by
    unfold A
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_conjTranspose,
      norm_mul, norm_pow, Complex.norm_of_nonneg hc.le, norm_mul, norm_star, pow_two]
  have hpos := hp.posSemidef.conjTranspose_mul_mul_same D
  rw [← hdet, Complex.re_eq_norm.mpr hpos.det_nonneg]
  by_cases hz : A.det = 0
  · rw [hz, norm_zero]
    exact norm_nonneg _
  exact det_monotone (ha.posDef_iff_det_ne_zero.mpr hz) hdiff

end MMPCheck
end
