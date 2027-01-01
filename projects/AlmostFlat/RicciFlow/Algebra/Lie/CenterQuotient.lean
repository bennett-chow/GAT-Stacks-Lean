/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Quotient

/-! # Lie automorphisms on the quotient by the center

The quotient map is a Lie homomorphism. Every Lie equivalence preserves the full
center and therefore induces a Lie equivalence of the central quotient.
-/

namespace LieIdeal
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The natural quotient map, bundled as a Lie homomorphism. -/
def quotientLieHom (I : LieIdeal R L) : L →ₗ⁅R⁆ L ⧸ I where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' := rfl

@[simp] theorem quotientLieHom_apply (I : LieIdeal R L) (x : L) :
    I.quotientLieHom x = LieSubmodule.Quotient.mk x := rfl

theorem quotientLieHom_surjective (I : LieIdeal R L) :
    Function.Surjective I.quotientLieHom := Submodule.mkQ_surjective _

end LieIdeal

namespace LieEquiv
variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every Lie equivalence preserves the full Lie center. -/
theorem map_mem_center (e : L ≃ₗ⁅R⁆ L) {x : L} (hx : x ∈ LieAlgebra.center R L) :
    e x ∈ LieAlgebra.center R L := by
  rw [LieModule.mem_maxTrivSubmodule] at hx ⊢
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  change ⁅e z, e x⁆ = 0
  rw [← e.map_lie, hx z, map_zero]

/-- The actual induced automorphism on the quotient by the full center. -/
def quotientCenter (e : L ≃ₗ⁅R⁆ L) :
    (L ⧸ LieAlgebra.center R L) ≃ₗ⁅R⁆ (L ⧸ LieAlgebra.center R L) where
  toLinearMap := (LieAlgebra.center R L).toSubmodule.mapQ
    (LieAlgebra.center R L).toSubmodule e.toLinearEquiv.toLinearMap
    (fun _ hx => e.map_mem_center hx)
  map_lie' := by
    intro x y
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    rename_i x y
    change LieSubmodule.Quotient.mk (e ⁅x, y⁆) =
      LieSubmodule.Quotient.mk (N := LieAlgebra.center R L) ⁅e x, e y⁆
    rw [e.map_lie]
  invFun := (LieAlgebra.center R L).toSubmodule.mapQ
    (LieAlgebra.center R L).toSubmodule e.symm.toLinearEquiv.toLinearMap
    (fun _ hx => e.symm.map_mem_center hx)
  left_inv x := by
    induction x using Submodule.Quotient.induction_on
    rename_i x
    change LieSubmodule.Quotient.mk (e.symm (e x)) =
      LieSubmodule.Quotient.mk (N := LieAlgebra.center R L) x
    rw [e.symm_apply_apply]
  right_inv x := by
    induction x using Submodule.Quotient.induction_on
    rename_i x
    change LieSubmodule.Quotient.mk (e (e.symm x)) =
      LieSubmodule.Quotient.mk (N := LieAlgebra.center R L) x
    rw [e.apply_symm_apply]

@[simp] theorem quotientCenter_mk (e : L ≃ₗ⁅R⁆ L) (x : L) :
    e.quotientCenter (LieSubmodule.Quotient.mk x) = LieSubmodule.Quotient.mk (e x) := rfl

end LieEquiv
