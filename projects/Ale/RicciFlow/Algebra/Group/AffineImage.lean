/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Group.AffineAction

/-! # Translation index of an actual affine image

The translation index is the cardinality of the original homomorphism's
linear image. No split extension or faithful linear representation is needed.
-/

namespace SemidirectProduct
variable {Γ N A : Type*} [Group Γ] [Group N] [Group A] {ρ : A →* MulAut N}

/-- The translation index in the actual affine image is exactly the size of
its original linear projection image. -/
theorem translationKernel_range_index (σ : Γ →* N ⋊[ρ] A) :
    (translationKernel σ.range).index = Nat.card (rightHom.comp σ).range := by
  rw [translationKernel_index, MonoidHom.range_comp, Subgroup.range_subtype,
    MonoidHom.range_comp]

/-- Finite linear image gives finite translation index in the actual affine
image, without any chosen finite covering subgroup or split action. -/
theorem translationKernel_range_finiteIndex (σ : Γ →* N ⋊[ρ] A)
    [Finite (rightHom.comp σ).range] : (translationKernel σ.range).FiniteIndex := by
  constructor
  rw [translationKernel_range_index]
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

end SemidirectProduct
