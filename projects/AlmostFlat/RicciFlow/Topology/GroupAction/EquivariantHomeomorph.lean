/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homeomorph.Quotient

/-! # Transporting actual actions and quotients through an equivariant homeomorphism

The target action may be the image of the source acting group. Surjectivity of
the group homomorphism suffices: no artificial splitting is supplied, and the
quotient equivalence is induced by the original map on representatives.
-/

open Function Set
namespace Homeomorph
variable {Γ Λ X Y : Type*} [Group Γ] [Group Λ]
  [TopologicalSpace X] [TopologicalSpace Y] [MulAction Γ X] [MulAction Λ Y]

/-- Proper discontinuity transports through an actual equivariant homeomorphism
and a surjective homomorphism of the acting groups. -/
theorem properlyDiscontinuousSMul_of_surjective_equivariant
    [ProperlyDiscontinuousSMul Γ X] (e : X ≃ₜ Y) (ρ : Γ →* Λ)
    (hρ : Surjective ρ) (heq : ∀ a x, e (a • x) = ρ a • e x) :
    ProperlyDiscontinuousSMul Λ Y := by
  constructor
  intro K L hK hL
  have hfinite := finite_disjoint_inter_image (Γ := Γ)
    (hK.image e.symm.continuous) (hL.image e.symm.continuous)
  apply (hfinite.image ρ).subset
  intro a ha
  obtain ⟨b, rfl⟩ := hρ a
  refine ⟨b, ?_, rfl⟩
  obtain ⟨z, ⟨y, hy, rfl⟩, hz⟩ := ha
  refine ⟨b • e.symm y, ⟨e.symm y, ⟨y, hy, rfl⟩, rfl⟩, ρ b • y, hz, ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, heq, e.apply_symm_apply]

/-- Freeness transports to the target action. Injectivity of the group map is
not an extra assumption: the actual source action and equivariance suffice. -/
theorem isCancelSMul_of_surjective_equivariant [IsCancelSMul Γ X]
    (e : X ≃ₜ Y) (ρ : Γ →* Λ) (hρ : Surjective ρ)
    (heq : ∀ a x, e (a • x) = ρ a • e x) : IsCancelSMul Λ Y := by
  refine { toIsLeftCancelSMul := inferInstance, right_cancel' := ?_ }
  intro a b y hab
  obtain ⟨a', rfl⟩ := hρ a
  obtain ⟨b', rfl⟩ := hρ b
  apply congrArg ρ
  apply IsCancelSMul.right_cancel a' b' (e.symm y)
  apply e.injective
  simpa only [heq, e.apply_symm_apply] using hab

/-- Continuity of each action map transports to the actual image action. -/
theorem continuousConstSMul_of_surjective_equivariant [ContinuousConstSMul Γ X]
    (e : X ≃ₜ Y) (ρ : Γ →* Λ) (hρ : Surjective ρ)
    (heq : ∀ a x, e (a • x) = ρ a • e x) : ContinuousConstSMul Λ Y := by
  constructor
  intro a
  obtain ⟨b, rfl⟩ := hρ a
  have hmap : (fun y : Y => ρ b • y) = fun y => e (b • e.symm y) := by
    funext y
    rw [heq, e.apply_symm_apply]
  rw [hmap]
  exact e.continuous.comp ((continuous_const_smul b).comp e.symm.continuous)

/-- The actual equivariant homeomorphism induces a homeomorphism of orbit
quotients, including when the target acting group is just the source image. -/
def orbitQuotientCongr (e : X ≃ₜ Y) (ρ : Γ →* Λ) (hρ : Surjective ρ)
    (heq : ∀ a x, e (a • x) = ρ a • e x) :
    MulAction.orbitRel.Quotient Γ X ≃ₜ MulAction.orbitRel.Quotient Λ Y :=
  Homeomorph.Quotient.congr e fun x y => by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨ρ a, (heq a y).symm.trans (congrArg e ha)⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := hρ b
      exact ⟨a, e.injective ((heq a y).trans hb)⟩

/-- The quotient homeomorphism is induced by the original map on representatives. -/
theorem orbitQuotientCongr_mk (e : X ≃ₜ Y) (ρ : Γ →* Λ) (hρ : Surjective ρ)
    (heq : ∀ a x, e (a • x) = ρ a • e x) (x : X) :
    e.orbitQuotientCongr ρ hρ heq (Quotient.mk (MulAction.orbitRel Γ X) x) =
      Quotient.mk (MulAction.orbitRel Λ Y) (e x) := rfl

end Homeomorph
