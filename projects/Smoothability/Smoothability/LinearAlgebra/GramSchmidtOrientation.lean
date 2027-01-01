/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.Matrix.Block

/-! # Orientation preservation under Gram–Schmidt

The original coordinate matrix is upper unitriangular. Normalization rescales its
columns by strictly positive inverse norms. Both original Gram–Schmidt bases
therefore have the orientation of the input real basis, including the empty basis.
-/

public section
noncomputable section

open InnerProductSpace Module

namespace Module.Basis

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

/-- The actual Gram–Schmidt vectors have determinant one in their input basis. -/
theorem det_gramSchmidt (b : Basis ι 𝕜 E) : b.det (gramSchmidt 𝕜 b) = 1 := by
  have htri : (b.toMatrix (gramSchmidt 𝕜 b)).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    exact gramSchmidt_triangular hij b
  rw [b.det_apply, Matrix.det_of_isUpperTriangular htri]
  simp only [Basis.toMatrix_apply, b.repr_gramSchmidt_self_eq_one, Finset.prod_const_one]

/-- The normalized actual Gram–Schmidt vectors have determinant equal to the product
of the positive inverse norms used to normalize their columns. -/
theorem det_gramSchmidtNormed (b : Basis ι 𝕜 E) :
    b.det (gramSchmidtNormed 𝕜 b) = ∏ i, (‖gramSchmidt 𝕜 b i‖ : 𝕜)⁻¹ := by
  have htri : (b.toMatrix (gramSchmidtNormed 𝕜 b)).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    change b.repr ((‖gramSchmidt 𝕜 b j‖ : 𝕜)⁻¹ • gramSchmidt 𝕜 b j) i = 0
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, gramSchmidt_triangular hij b, mul_zero]
  rw [b.det_apply, Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_congr rfl
  intro i _
  change b.repr ((‖gramSchmidt 𝕜 b i‖ : 𝕜)⁻¹ • gramSchmidt 𝕜 b i) i = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_gramSchmidt_self_eq_one, mul_one]

end Module.Basis

namespace InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]

/-- Gram–Schmidt orthogonalization preserves the orientation of an arbitrary finite real basis. -/
theorem gramSchmidtBasis_orientation (b : Basis ι ℝ E) :
    (gramSchmidtBasis b).orientation = b.orientation := by
  apply Eq.symm
  apply (b.orientation_eq_iff_det_pos (gramSchmidtBasis b)).mpr
  rw [coe_gramSchmidtBasis, b.det_gramSchmidt]
  exact zero_lt_one

/-- Gram–Schmidt orthonormalization preserves the orientation of an arbitrary finite real basis.
Finite dimensionality and the dimension equality are derived from that same input basis. -/
theorem gramSchmidtOrthonormalBasis_orientation (b : Basis ι ℝ E) :
    let : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    (gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b).toBasis.orientation =
      b.orientation := by
  let : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have happ : ((gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b).toBasis : ι → E) =
      gramSchmidtNormed ℝ b := by
    funext i
    exact gramSchmidtOrthonormalBasis_apply (Module.finrank_eq_card_basis b)
      (LinearIndependent.ne_zero i (gramSchmidtNormed_linearIndependent b.linearIndependent))
  apply Eq.symm
  apply (b.orientation_eq_iff_det_pos _).mpr
  rw [happ, b.det_gramSchmidtNormed]
  exact Finset.prod_pos (fun i _ =>
    inv_pos.mpr (norm_pos_iff.mpr (gramSchmidt_ne_zero i b.linearIndependent)))

end InnerProductSpace
