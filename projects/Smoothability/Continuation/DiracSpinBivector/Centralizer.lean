import Smoothability.LinearAlgebra.PositiveSpinHermitian
import Mathlib.Tactic.LinearCombination

/-! The commutant of the original four-dimensional positive Clifford symbol. -/
noncomputable section
open scoped Matrix
namespace Smoothability.PositiveCliffordQuaternionic

private theorem zero_of_equal_and_imaginary_negative (z w : ℂ)
    (h : z = w) (hi : -(z * Complex.I) = Complex.I * w) : z = 0 := by
  subst w
  have hz : z * (2 * Complex.I) = 0 := by linear_combination -hi
  exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero)

/-- A complex matrix commuting with every original real Clifford vector is scalar. -/
theorem eq_smul_one_of_commutes_symbol (D : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ v : Fin 4 → ℝ, D * symbol v = symbol v * D) :
    D = D 0 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h200 := congrFun (congrFun (h (Pi.single 2 1)) 0) 0
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h200
  have h300 := congrFun (congrFun (h (Pi.single 3 1)) 0) 0
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h300
  have h000 := congrFun (congrFun (h (Pi.single 0 1)) 0) 0
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h000
  have h100 := congrFun (congrFun (h (Pi.single 1 1)) 0) 0
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h100
  have h001 := congrFun (congrFun (h (Pi.single 0 1)) 0) 1
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h001
  have h101 := congrFun (congrFun (h (Pi.single 1 1)) 0) 1
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h101
  have h010 := congrFun (congrFun (h (Pi.single 0 1)) 1) 0
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h010
  have h110 := congrFun (congrFun (h (Pi.single 1 1)) 1) 0
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h110
  have h011 := congrFun (congrFun (h (Pi.single 0 1)) 1) 1
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h011
  have h111 := congrFun (congrFun (h (Pi.single 1 1)) 1) 1
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h111
  have h003 := congrFun (congrFun (h (Pi.single 0 1)) 0) 3
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h003
  have h012 := congrFun (congrFun (h (Pi.single 0 1)) 1) 2
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h012
  have h201 := congrFun (congrFun (h (Pi.single 2 1)) 0) 1
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h201
  have h002 := congrFun (congrFun (h (Pi.single 0 1)) 0) 2
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h002
  have h013 := congrFun (congrFun (h (Pi.single 0 1)) 1) 3
  norm_num [symbol, Matrix.mul_apply, Fin.sum_univ_succ] at h013
  have hz01 := zero_of_equal_and_imaginary_negative _ _ h200 h300
  have hz02 := zero_of_equal_and_imaginary_negative _ _ h000 h100
  have hz03 := zero_of_equal_and_imaginary_negative _ _ h001 h101
  have hz12 := zero_of_equal_and_imaginary_negative _ _ h010 h110
  have hz13 := zero_of_equal_and_imaginary_negative _ _ h011 h111
  have hz10 : D 1 0 = 0 := h200.symm.trans hz01
  have hz20 : D 2 0 = 0 := h000.symm.trans hz02
  have hz21 : D 2 1 = 0 := h001.symm.trans hz03
  have hz30 : D 3 0 = 0 := h010.symm.trans hz12
  have hz31 : D 3 1 = 0 := h011.symm.trans hz13
  have hz23 : D 2 3 = 0 := h003.symm.trans hz01
  have hz32 : D 3 2 = 0 := h012.symm.trans hz10
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hz01, hz02, hz03, hz10, hz12, hz13, hz20, hz21, hz23,
      hz30, hz31, hz32, ← h201, ← h002, ← h013]

/-- The quaternionic and skew-Hermitian conditions remove the scalar Clifford commutant. -/
theorem eq_zero_of_commutes_symbol_of_quaternionic_of_skewHermitian
    (D : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ v : Fin 4 → ℝ, D * symbol v = symbol v * D)
    (hQ : ∀ ψ : Fin 4 → ℂ, D *ᵥ quaternionic ψ = quaternionic (D *ᵥ ψ))
    (hH : ∀ ψ φ : Fin 4 → ℂ,
      spinorHermitian (D *ᵥ ψ) φ + spinorHermitian ψ (D *ᵥ φ) = 0) : D = 0 := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, D = z • (1 : Matrix (Fin 4) (Fin 4) ℂ) :=
    ⟨D 0 0, eq_smul_one_of_commutes_symbol D h⟩
  have hq := congrFun (hQ (Pi.single 0 1)) 3
  have hh := hH (Pi.single 0 1) (Pi.single 0 1)
  rw [hz] at hq hh ⊢
  have hq' : z = star z := by
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec, quaternionic] using hq
  have hh' : star z + z = 0 := by
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec, spinorHermitian_apply,
      Fin.sum_univ_succ] using hh
  have hz0 : z = 0 := by linear_combination (hq' + hh') / 2
  rw [hz0, zero_smul]

end Smoothability.PositiveCliffordQuaternionic
