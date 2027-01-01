/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Group.AffineAction

/-! # Constructing affine representations from an equivariant map

The translation is determined by one basepoint, and its noncommutative cocycle
law follows from the actual equivariance identity. The resulting representation
lands in the genuine affine group, whose linear factor is `MulAut G`.
-/

namespace SemidirectProduct
variable {Γ X G : Type*} [Group Γ] [Group G] [MulAction Γ X]

/-- The translation part forced by the value of a map at one basepoint. -/
def developmentTranslation (ρ : Γ →* MulAut G) (F : X → G) (p : X) (a : Γ) : G :=
  F (a • p) * (ρ a (F p))⁻¹

/-- Actual affine equivariance forces the noncommutative translation cocycle law. -/
theorem developmentTranslation_mul (ρ : Γ →* MulAut G) (F : X → G) (p : X)
    (heq : ∀ a x, F (a • x) = developmentTranslation ρ F p a * ρ a (F x))
    (a b : Γ) :
    developmentTranslation ρ F p (a * b) =
      developmentTranslation ρ F p a * ρ a (developmentTranslation ρ F p b) := by
  unfold developmentTranslation
  rw [mul_smul, heq a (b • p)]
  simp only [developmentTranslation, map_mul, map_inv, MulAut.mul_apply]
  simp only [mul_assoc]

/-- The actual affine representation constructed from a developing map and its
transformation law; the cocycle law is proved rather than supplied. -/
def affineRepresentationOfDevelopment (ρ : Γ →* MulAut G) (F : X → G) (p : X)
    (heq : ∀ a x, F (a • x) = developmentTranslation ρ F p a * ρ a (F x)) :
    Γ →* G ⋊[MonoidHom.id (MulAut G)] MulAut G where
  toFun a := ⟨developmentTranslation ρ F p a, ρ a⟩
  map_one' := by ext <;> simp [developmentTranslation]
  map_mul' a b := by
    apply SemidirectProduct.ext
    · exact developmentTranslation_mul ρ F p heq a b
    · exact map_mul ρ a b

/-- The linear factor of the constructed affine representation is exactly the
specified automorphism representation. -/
theorem affineRepresentationOfDevelopment_right (ρ : Γ →* MulAut G) (F : X → G) (p : X)
    (heq : ∀ a x, F (a • x) = developmentTranslation ρ F p a * ρ a (F x)) (a : Γ) :
    (affineRepresentationOfDevelopment ρ F p heq a).right = ρ a := rfl

/-- The original map genuinely intertwines the source action and the constructed
affine action on its target group. -/
theorem affineRepresentationOfDevelopment_smul (ρ : Γ →* MulAut G) (F : X → G) (p : X)
    (heq : ∀ a x, F (a • x) = developmentTranslation ρ F p a * ρ a (F x)) (a : Γ) (x : X) :
    affineRepresentationOfDevelopment ρ F p heq a • F x = F (a • x) :=
  (heq a x).symm

/-- An injective development of a faithful source action gives a faithful
representation in the genuine affine group. No faithfulness of its linear part
is needed. -/
theorem affineRepresentationOfDevelopment_injective [FaithfulSMul Γ X]
    (ρ : Γ →* MulAut G) (F : X → G) (p : X)
    (heq : ∀ a x, F (a • x) = developmentTranslation ρ F p a * ρ a (F x))
    (hF : Function.Injective F) :
    Function.Injective (affineRepresentationOfDevelopment ρ F p heq) := by
  intro a b hab
  apply eq_of_smul_eq_smul (α := X)
  intro x
  apply hF
  rw [← affineRepresentationOfDevelopment_smul ρ F p heq a x,
    ← affineRepresentationOfDevelopment_smul ρ F p heq b x, hab]

end SemidirectProduct
