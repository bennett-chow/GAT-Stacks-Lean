/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted base change of a generator to the complex fiber.
-/
import CartierMetric

/-! # The fiber of a free module of rank one -/

noncomputable section
open TensorProduct

namespace MMPCheck.Projective

variable {A : Type} [CommRing A] [Algebra A ℂ] {L : Type} [AddCommGroup L] [Module A L]

/-- The image of a generator gives a basis of the complex fiber. -/
theorem fiber_generator (e : A ≃ₗ[A] L) :
    ∃ b : ℂ ≃ₗ[ℂ] (ℂ ⊗[A] L), b 1 = (1 : ℂ) ⊗ₜ[A] (e 1) :=
  ⟨(AlgebraTensorModule.rid A ℂ ℂ).symm.trans (e.baseChange A ℂ A L), rfl⟩

/-- A change of generator acts on the fiber by its value at the point. -/
theorem fiber_smul (a : A) (v : L) :
    (1 : ℂ) ⊗ₜ[A] (a • v) = algebraMap A ℂ a • ((1 : ℂ) ⊗ₜ[A] v) := by
  rw [IsScalarTower.algebraMap_smul, TensorProduct.tmul_smul]

end MMPCheck.Projective

end
