/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.IntegrationAction

/-! # The actual integrated action has exactly the original linear image

Equality is detected by the actual tangent map and proved in the reverse
direction by uniqueness of smooth group homomorphisms. Thus finite holonomy
and its cardinality pass to the actual automorphism group without extra input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieGroup
open scoped Manifold ContDiff
namespace LieAlgebra.OrderedIntegration
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {Γ : Type*} [_root_.Group Γ]
private local instance (s : OrderedIntegration L) :
    LieGroup s.model (minSmoothness ℝ 3) s.Group :=
  LieGroup.of_le (n := ∞) (by simp)

/-- Two integrated automorphisms agree exactly when their original linear maps agree. -/
theorem integrateRepresentation_eq_iff (s : OrderedIntegration L) (ρ : Representation ℝ Γ L)
    (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆) (a b : Γ) :
    s.integrateRepresentation ρ hρ a = s.integrateRepresentation ρ hρ b ↔ ρ a = ρ b := by
  constructor
  · intro h
    ext v
    apply s.tangentEquiv.injective
    have hd := congrArg (fun f : MulAut s.Group => homTangentMap
      (I := s.model) (I' := s.model) f.toMonoidHom (s.tangentEquiv v)) h
    simpa only [s.homTangentMap_integrateRepresentation] using! hd
  · intro h
    let : ContractibleSpace s.Group := s.coordinates.contractibleSpace
    have hh : (s.integrateRepresentation ρ hρ a).toMonoidHom =
        (s.integrateRepresentation ρ hρ b).toMonoidHom := by
      apply hom_eq_of_homTangentMap_eq _ _ (s.contMDiff_integrateRepresentation ρ hρ a)
        (s.contMDiff_integrateRepresentation ρ hρ b)
      ext v
      obtain ⟨v, rfl⟩ := s.tangentEquiv.surjective v
      change homTangentMap _ (s.tangentEquiv v) = homTangentMap _ (s.tangentEquiv v)
      rw [s.homTangentMap_integrateRepresentation, s.homTangentMap_integrateRepresentation, h]
    ext x
    exact congrArg (fun f : s.Group →* s.Group => f x) hh

/-- The actual automorphism image is equivalent to the original representation
image, even when the original acting group is infinite or the action is not faithful. -/
def integrateRepresentationRangeEquiv (s : OrderedIntegration L) (ρ : Representation ℝ Γ L)
    (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆) :
    Set.range ρ ≃ (s.integrateRepresentation ρ hρ).range := by
  let f : Set.range ρ → (s.integrateRepresentation ρ hρ).range :=
    fun u => (s.integrateRepresentation ρ hρ).rangeRestrict u.property.choose
  apply Equiv.ofBijective f
  constructor
  · intro u v huv
    apply Subtype.ext
    have h := (s.integrateRepresentation_eq_iff ρ hρ _ _).mp (congrArg Subtype.val huv)
    exact u.property.choose_spec.symm.trans (h.trans v.property.choose_spec)
  · intro v
    obtain ⟨a, ha⟩ := v.property
    let u : Set.range ρ := ⟨ρ a, a, rfl⟩
    refine ⟨u, Subtype.ext ?_⟩
    exact ((s.integrateRepresentation_eq_iff ρ hρ _ a).mpr u.property.choose_spec).trans ha

/-- The image equivalence is induced by integration of the same original action element. -/
theorem integrateRepresentationRangeEquiv_apply (s : OrderedIntegration L)
    (ρ : Representation ℝ Γ L) (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆) (a : Γ) :
    (s.integrateRepresentationRangeEquiv ρ hρ ⟨ρ a, a, rfl⟩ : MulAut s.Group) =
      s.integrateRepresentation ρ hρ a := by
  apply (s.integrateRepresentation_eq_iff ρ hρ _ a).mpr
  exact (⟨ρ a, a, rfl⟩ : Set.range ρ).property.choose_spec

/-- Integration preserves the exact cardinality of the original holonomy image. -/
theorem card_range_integrateRepresentation (s : OrderedIntegration L) (ρ : Representation ℝ Γ L)
    (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆) :
    Nat.card (s.integrateRepresentation ρ hρ).range = Nat.card (Set.range ρ) :=
  Nat.card_congr (s.integrateRepresentationRangeEquiv ρ hρ).symm

/-- Finite original holonomy gives finite actual integrated automorphism image. -/
theorem finite_range_integrateRepresentation (s : OrderedIntegration L)
    (ρ : Representation ℝ Γ L) (hρ : ∀ a v w, ρ a ⁅v, w⁆ = ⁅ρ a v, ρ a w⁆)
    [Finite (Set.range ρ)] : Finite (s.integrateRepresentation ρ hρ).range :=
  Finite.of_equiv _ (s.integrateRepresentationRangeEquiv ρ hρ)

end LieAlgebra.OrderedIntegration
