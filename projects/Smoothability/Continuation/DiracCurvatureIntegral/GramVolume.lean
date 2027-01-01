module

public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.LinearAlgebra.Orientation.Basis

/-! The actual oriented volume form and the metric Gram determinant. -/
public section
noncomputable section
open Module
namespace Orientation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} [Fact (finrank ℝ E = n)]

/-- The absolute oriented volume of an arbitrary top-dimensional family is the
square root of its actual Gram determinant, including dependent and empty families. -/
theorem abs_volumeForm_apply_eq_sqrt_det_gram (o : Orientation ℝ E (Fin n))
    (v : Fin n → E) : |o.volumeForm v| = Real.sqrt (Matrix.gram ℝ v).det := by
  let e : OrthonormalBasis (Fin n) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr (Fact.out : finrank ℝ E = n))
  have hgram : (Matrix.gram ℝ v).det = (e.toBasis.det v) ^ 2 := by
    rw [Matrix.gram_eq_conjTranspose_mul e, Matrix.det_mul, Matrix.det_conjTranspose]
    simp only [star_trivial, Basis.det_apply, pow_two]
    rfl
  rw [o.volumeForm_robust' e, hgram, Real.sqrt_sq_eq_abs]

omit [FiniteDimensional ℝ E] in
/-- On any orthonormal basis the relative orientation sign is exactly the volume
coefficient. This includes both orientations in dimension zero. -/
theorem volumeForm_apply_orthonormalBasis_eq_signBasis (o : Orientation ℝ E (Fin n))
    (e : OrthonormalBasis (Fin n) ℝ E) :
    o.volumeForm e = (o.signBasis e.toBasis : ℝ) := by
  rcases e.toBasis.orientation_eq_or_eq_neg o with h | h
  · rw [h, volumeForm_robust _ e rfl, signBasis_orientation, ← e.coe_toBasis,
      Basis.det_self]
    norm_num
  · rw [h, volumeForm_neg_orientation, signBasis_neg, signBasis_orientation,
      volumeForm_robust _ e rfl]
    simp only [neg_apply, ← e.coe_toBasis, Basis.det_self,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]

omit [FiniteDimensional ℝ E] in
/-- On any basis the oriented volume is its relative orientation sign times the
square root of the metric Gram determinant. -/
theorem volumeForm_apply_basis_eq_signBasis_mul_sqrt_det_gram
    (o : Orientation ℝ E (Fin n)) (b : Basis (Fin n) ℝ E) :
    o.volumeForm b = (o.signBasis b : ℝ) * Real.sqrt (Matrix.gram ℝ b).det := by
  let _ : FiniteDimensional ℝ E := Module.Finite.of_basis b
  let e : OrthonormalBasis (Fin n) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr (Fact.out : finrank ℝ E = n))
  have he : o.volumeForm b = (o.signBasis e.toBasis : ℝ) * e.toBasis.det b := by
    calc
      o.volumeForm b = o.volumeForm e * e.toBasis.det b :=
        congrArg (fun f : E [⋀^Fin n]→ₗ[ℝ] ℝ => f b)
          (o.volumeForm.eq_smul_basis_det e.toBasis)
      _ = _ := by rw [o.volumeForm_apply_orthonormalBasis_eq_signBasis e]
  have hd := (e.toBasis.isUnit_det b).ne_zero
  have ha : Real.sqrt (Matrix.gram ℝ b).det = |e.toBasis.det b| := by
    rw [← o.abs_volumeForm_apply_eq_sqrt_det_gram, o.volumeForm_robust' e]
  rw [he, ha, ← o.signBasis_mul_det_div_abs e.toBasis b]
  calc
    _ = (o.signBasis b : ℝ) * ((e.toBasis.det b) ^ 2 / |e.toBasis.det b|) := by ring
    _ = _ := by
      rw [← sq_abs (e.toBasis.det b), pow_two,
        mul_div_cancel_right₀ _ (abs_ne_zero.mpr hd)]

end Orientation
