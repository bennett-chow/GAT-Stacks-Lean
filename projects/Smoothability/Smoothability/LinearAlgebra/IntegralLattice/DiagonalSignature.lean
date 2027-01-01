/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.IntegralNormalForms
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.BilinearForm.Diagonalization

/-! # Inertia counts of actual integral diagonalizations -/

public section

namespace LinearMap.BilinForm

/-- The standard coordinate basis has the prescribed diagonal Gram matrix. -/
theorem integralDiagonal_basis_apply {n : ℕ} (d : Fin n → ℤ) (i j : Fin n) :
    integralDiagonal d (Pi.basisFun ℤ (Fin n) i) (Pi.basisFun ℤ (Fin n) j) =
      if i = j then d i else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [integralDiagonal_apply, Pi.basisFun_apply, Pi.single_apply]
  · simp [integralDiagonal_apply, Pi.basisFun_apply, Pi.single_apply, h, Ne.symm h]

end LinearMap.BilinForm

namespace TauCeti.IntegralLattice

open LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- An integral diagonalization extends to the corresponding rational diagonalization
of the actual ambient quadratic form. -/
theorem equivalent_weightedSumSquares_of_integral_diagonalization
    (L : IntegralLattice V) {n : ℕ} (d : Fin n → ℤ)
    (e : (integralDiagonal d).IsometryEquiv L.integralForm) :
    L.form.toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℚ (fun i => (d i : ℚ))) := by
  classical
  let b := (Pi.basisFun ℤ (Fin n)).map e.toLinearEquiv
  let c := b.extendOfIsLattice ℚ
  have hb (i j : Fin n) : L.integralForm (b i) (b j) = if i = j then d i else 0 := by
    dsimp only [b]
    rw [Module.Basis.map_apply, Module.Basis.map_apply]
    change L.integralForm (e (Pi.basisFun ℤ (Fin n) i)) (e (Pi.basisFun ℤ (Fin n) j)) = _
    rw [e.map_app, integralDiagonal_basis_apply]
  have hc (i j : Fin n) : L.form (c i) (c j) = if i = j then (d i : ℚ) else 0 := by
    dsimp only [c]
    rw [Module.Basis.extendOfIsLattice_apply, Module.Basis.extendOfIsLattice_apply,
      ← L.integralForm_cast, hb]
    split_ifs <;> simp
  have horth : L.form.IsOrthoᵢ c := by
    intro i j hij
    change L.form (c i) (c j) = 0
    simp [hc, hij]
  have h := L.isSymm.equivalent_weightedSumSquares_of_iIsOrtho c horth
  simpa only [hc, ite_true] using h

/-- The positive index equals the number of positive entries of any integral diagonalization. -/
theorem sigPos_eq_card_pos_of_integral_diagonalization
    (L : IntegralLattice V) {n : ℕ} (d : Fin n → ℤ)
    (e : (integralDiagonal d).IsometryEquiv L.integralForm) :
    L.sigPos = (Finset.univ.filter fun i => 0 < d i).card := by
  classical
  have h := QuadraticForm.sigPos_of_equiv_weightedSumSquares
    (L.equivalent_weightedSumSquares_of_integral_diagonalization d e)
  simpa only [Int.cast_pos, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] using h

/-- The negative index equals the number of negative entries of any integral diagonalization. -/
theorem sigNeg_eq_card_neg_of_integral_diagonalization
    (L : IntegralLattice V) {n : ℕ} (d : Fin n → ℤ)
    (e : (integralDiagonal d).IsometryEquiv L.integralForm) :
    L.sigNeg = (Finset.univ.filter fun i => d i < 0).card := by
  classical
  have h := QuadraticForm.sigNeg_of_equiv_weightedSumSquares
    (L.equivalent_weightedSumSquares_of_integral_diagonalization d e)
  simpa only [Int.cast_lt_zero, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] using h

end TauCeti.IntegralLattice
