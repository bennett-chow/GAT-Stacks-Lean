/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinHermitian

/-! # Quaternionic conjugation of the original Hermitian form -/

public section
noncomputable section

namespace Smoothability.PositiveCliffordQuaternionic

/-- The original quaternionic map conjugates the literal Hermitian pairing
on the same four-coordinate spinor carrier. No norm is replaced. -/
theorem spinorHermitian_quaternionic (ψ φ : Fin 4 → ℂ) :
    spinorHermitian (quaternionic ψ) (quaternionic φ) =
      star (spinorHermitian ψ φ) := by
  simp [spinorHermitian_apply, quaternionic, Fin.sum_univ_four]
  ring

end Smoothability.PositiveCliffordQuaternionic
