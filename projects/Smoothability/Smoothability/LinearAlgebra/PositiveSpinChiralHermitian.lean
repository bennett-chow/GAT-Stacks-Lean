/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinHermitian
public import Smoothability.LinearAlgebra.PositiveSpinChiralSplitting

/-! # Orthogonality and energy of the original canonical chiral projections -/

public section
noncomputable section

namespace Smoothability.PositiveCliffordQuaternionic

local notation "S" => Fin 4 → ℂ

/-- The two original chiral projections are orthogonal for the literal pairing. -/
theorem spinorHermitian_positive_negative (ψ φ : S) :
    spinorHermitian (positiveChiralProjection ψ : S)
      (negativeChiralProjection φ : S) = 0 := by
  rw [spinorHermitian_apply]
  apply Finset.sum_eq_zero
  intro i _
  fin_cases i <;> simp [positiveChiralProjection_coe, negativeChiralProjection_coe]

/-- The literal original Hermitian pairing splits into its two chiral pairings. -/
theorem spinorHermitian_chiralProjections (ψ φ : S) :
    spinorHermitian ψ φ =
      spinorHermitian (positiveChiralProjection ψ : S) (positiveChiralProjection φ : S) +
      spinorHermitian (negativeChiralProjection ψ : S) (negativeChiralProjection φ : S) := by
  simp only [spinorHermitian_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> simp [positiveChiralProjection_coe, negativeChiralProjection_coe]

/-- Positive projection does not increase the original real Hermitian self-energy. -/
theorem spinorHermitian_positiveProjection_le (ψ : S) :
    (spinorHermitian (positiveChiralProjection ψ : S)
      (positiveChiralProjection ψ : S)).re ≤ (spinorHermitian ψ ψ).re := by
  have hn : 0 ≤ (spinorHermitian (negativeChiralProjection ψ : S)
      (negativeChiralProjection ψ : S)).re := by
    rw [spinorHermitian_self, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [spinorHermitian_chiralProjections ψ ψ, Complex.add_re]
  exact le_add_of_nonneg_right hn

/-- Negative projection does not increase the original real Hermitian self-energy. -/
theorem spinorHermitian_negativeProjection_le (ψ : S) :
    (spinorHermitian (negativeChiralProjection ψ : S)
      (negativeChiralProjection ψ : S)).re ≤ (spinorHermitian ψ ψ).re := by
  have hp : 0 ≤ (spinorHermitian (positiveChiralProjection ψ : S)
      (positiveChiralProjection ψ : S)).re := by
    rw [spinorHermitian_self, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rw [spinorHermitian_chiralProjections ψ ψ, Complex.add_re]
  exact le_add_of_nonneg_left hp

end Smoothability.PositiveCliffordQuaternionic
