import Smoothability.LinearAlgebra.PositiveSpinHermitian
import Mathlib.Tactic.LinearCombination

/-! Traces of quaternionic skew-Hermitian endomorphisms of the original spinor model. -/
noncomputable section
open scoped Matrix
namespace Smoothability.PositiveCliffordQuaternionic

private theorem diagonal_pairs_sum_zero
    (D : Matrix (Fin 4) (Fin 4) ℂ)
    (hQ : ∀ ψ : Fin 4 → ℂ, D *ᵥ quaternionic ψ = quaternionic (D *ᵥ ψ))
    (hH : ∀ ψ φ : Fin 4 → ℂ,
      spinorHermitian (D *ᵥ ψ) φ + spinorHermitian ψ (D *ᵥ φ) = 0) :
    D 0 0 + D 3 3 = 0 ∧ D 1 1 + D 2 2 = 0 := by
  have hq0 := congrFun (hQ (Pi.single 0 1)) 3
  have hq1 := congrFun (hQ (Pi.single 1 1)) 2
  have hh0 := hH (Pi.single 0 1) (Pi.single 0 1)
  have hh1 := hH (Pi.single 1 1) (Pi.single 1 1)
  norm_num [quaternionic, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hq0 hq1
  norm_num [spinorHermitian_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    at hh0 hh1
  norm_num [Pi.single_apply] at hh1
  constructor
  · linear_combination hq0 + hh0
  · linear_combination hq1 + hh1

/-- Quaternionic skew-Hermitian matrices have zero ordinary complex trace. -/
theorem trace_eq_zero_of_quaternionic_of_skewHermitian
    (D : Matrix (Fin 4) (Fin 4) ℂ)
    (hQ : ∀ ψ : Fin 4 → ℂ, D *ᵥ quaternionic ψ = quaternionic (D *ᵥ ψ))
    (hH : ∀ ψ φ : Fin 4 → ℂ,
      spinorHermitian (D *ᵥ ψ) φ + spinorHermitian ψ (D *ᵥ φ) = 0) :
    Matrix.trace D = 0 := by
  obtain ⟨h0, h1⟩ := diagonal_pairs_sum_zero D hQ hH
  norm_num [Matrix.trace, Matrix.diag, Fin.sum_univ_succ]
  linear_combination h0 + h1

/-- The original chirality-weighted trace also vanishes. No Clifford commutant
or chirality-preservation premise is needed. -/
theorem trace_chirality_mul_eq_zero_of_quaternionic_of_skewHermitian
    (D : Matrix (Fin 4) (Fin 4) ℂ)
    (hQ : ∀ ψ : Fin 4 → ℂ, D *ᵥ quaternionic ψ = quaternionic (D *ᵥ ψ))
    (hH : ∀ ψ φ : Fin 4 → ℂ,
      spinorHermitian (D *ᵥ ψ) φ + spinorHermitian ψ (D *ᵥ φ) = 0) :
    Matrix.trace (chirality * D) = 0 := by
  obtain ⟨h0, h1⟩ := diagonal_pairs_sum_zero D hQ hH
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, chirality, Fin.sum_univ_succ]
  linear_combination h0 - h1

end Smoothability.PositiveCliffordQuaternionic
