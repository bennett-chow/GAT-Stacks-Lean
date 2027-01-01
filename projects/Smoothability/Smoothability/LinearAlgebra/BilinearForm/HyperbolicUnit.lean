/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.GramSplitting
import Mathlib.Tactic.Ring

/-!
# Diagonalizing a hyperbolic plane together with a unit line

For `ε² = 1`, the integral basis `x+y`, `x-εz`, `x+y-εz` converts
`⟨ε⟩ ⊥ H` into `⟨ε⟩ ⊥ ⟨ε⟩ ⊥ ⟨-ε⟩`. The explicit inverse uses no division.
This supplies the parity-changing step in low-rank integral classification.
-/

public section

namespace LinearMap.BilinForm

variable {R : Type*} [CommRing R]

/-- A hyperbolic plane together with a line of square-one norm diagonalizes
through an equivalence whose forward and inverse coefficients lie in the ring. -/
def hyperbolicUnitDiagonalization (ε : R) (hε : ε * ε = 1) :
    (Matrix.toBilin' !![ε, 0, 0; 0, ε, 0; 0, 0, -ε]).IsometryEquiv
      (Matrix.toBilin' !![ε, 0, 0; 0, 0, 1; 0, 1, 0]) where
  toLinearEquiv :=
    { toFun := fun a => ![a 0 + a 1 + a 2, a 0 + a 2, -ε * (a 1 + a 2)]
      invFun := fun x => ![x 0 + ε * x 2, x 0 - x 1, x 1 - x 0 - ε * x 2]
      left_inv a := by
        ext i
        fin_cases i <;> simp [mul_add, ← mul_assoc, hε]
        ring
      right_inv x := by
        ext i
        fin_cases i <;> simp [mul_add, mul_sub, ← mul_assoc, hε] <;> ring
      map_add' a b := by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' r a := by
        ext i
        fin_cases i <;> simp <;> ring }
  map_app' a b := by
    simp [Matrix.toBilin'_apply, Fin.sum_univ_succ]
    ring

@[simp]
theorem hyperbolicUnitDiagonalization_apply (ε : R) (hε : ε * ε = 1) (a : Fin 3 → R) :
    hyperbolicUnitDiagonalization ε hε a =
      ![a 0 + a 1 + a 2, a 0 + a 2, -ε * (a 1 + a 2)] := by
  rfl

@[simp]
theorem hyperbolicUnitDiagonalization_symm_apply (ε : R) (hε : ε * ε = 1)
    (x : Fin 3 → R) :
    (hyperbolicUnitDiagonalization ε hε).symm x =
      ![x 0 + ε * x 2, x 0 - x 1, x 1 - x 0 - ε * x 2] := by
  rfl

end LinearMap.BilinForm
