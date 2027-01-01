/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinHermitian
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Complex.Norm

/-! # Original spinor supremum norm and literal Hermitian energy

Both estimates use the existing finite-Pi norm. No inner-product instance or
replacement norm is installed on the original spinor space.
-/

public section
namespace Smoothability.PositiveCliffordQuaternionic

local notation "S" => Fin 4 → ℂ

/-- The original supremum norm squared is bounded by the actual Hermitian energy. -/
theorem norm_sq_le_spinorHermitian_self (v : S) :
    ‖v‖ ^ 2 ≤ (spinorHermitian v v).re := by
  rw [spinorHermitian_self, Complex.ofReal_re]
  obtain ⟨⟨i, hi⟩, _⟩ := IsGreatest.pi_norm v
  rw [← hi]
  calc
    ‖v i‖ ^ 2 = Complex.normSq (v i) := (Complex.normSq_eq_norm_sq _).symm
    _ ≤ ∑ j : Fin 4, Complex.normSq (v j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)

/-- Four original coordinate squares are bounded by four times the supremum square. -/
theorem spinorHermitian_self_le_four_norm_sq (v : S) :
    (spinorHermitian v v).re ≤ 4 * ‖v‖ ^ 2 := by
  rw [spinorHermitian_self, Complex.ofReal_re]
  calc
    (∑ i : Fin 4, Complex.normSq (v i)) ≤ ∑ _i : Fin 4, ‖v‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Complex.normSq_eq_norm_sq]
      exact (sq_le_sq₀ (norm_nonneg (v i)) (norm_nonneg v)).2 (norm_le_pi_norm v i)
    _ = 4 * ‖v‖ ^ 2 := by simp

end Smoothability.PositiveCliffordQuaternionic
