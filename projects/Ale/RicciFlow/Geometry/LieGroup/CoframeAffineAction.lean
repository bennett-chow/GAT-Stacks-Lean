/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.InvariantMap
import RicciFlow.Geometry.LieGroup.MaurerCartan
import RicciFlow.Geometry.LieGroup.HomUnique
import RicciFlow.Algebra.Group.AffineCocycle

/-! # Actual affine actions from constant Maurer--Cartan transformation laws

Normalizing each smooth action map by its value at the identity yields an
actual group automorphism. Invariant-field preservation proves its
multiplicativity. No bracket-preservation, automorphism or affine cocycle
is supplied as a hypothesis.
-/

noncomputable section
open Function Manifold SemidirectProduct
open scoped Manifold ContDiff
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [I.Boundaryless] [T2Space G] [PreconnectedSpace G]
  {Γ : Type*} [Group Γ] [MulAction Γ G] [ContMDiffConstSMul I ∞ Γ G]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
variable (A : Γ → E →L[ℝ] E)
  (hA : ∀ a g v, maurerCartan (I := I) (a • g)
    (mfderiv I I (fun x : G => a • x) g v) = A a (maurerCartan g v))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [PreconnectedSpace G] in
private theorem normalizedAction_smooth (a : Γ) :
    ContMDiff I I ∞ (fun g : G => (a • (1 : G))⁻¹ * (a • g)) :=
  contMDiff_const.mul (contMDiff_const_smul a)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space G] [PreconnectedSpace G] in
include hA in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizedAction_invariant (a : Γ) (g : G) (v : E) :
    mfderiv I I (fun x : G => (a • (1 : G))⁻¹ * (a • x)) g
      (mulInvariantVectorField (I := I) v g) =
        mulInvariantVectorField (A a v) ((a • (1 : G))⁻¹ * (a • g)) := by
  have hact : mfderiv I I (fun x : G => a • x) g (mulInvariantVectorField v g) =
      mulInvariantVectorField (A a v) (a • g) := by
    apply (maurerCartan (I := I) (a • g)).injective
    rw [hA, maurerCartan_mulInvariantVectorField, maurerCartan_mulInvariantVectorField]
  have hc := congrArg (fun T => T (mulInvariantVectorField (I := I) v g))
    (mfderiv_comp (I' := I) g
      ((contMDiff_mul_left (I := I) (n := ∞) (a := (a • (1 : G))⁻¹)).mdifferentiableAt
        (by simp))
      ((contMDiff_const_smul (I := I) (n := ∞) a).mdifferentiableAt (by simp)))
  exact hc.trans (by
    change mfderiv I I (fun x : G => (a • (1 : G))⁻¹ * x) (a • g)
      (mfderiv I I (fun x : G => a • x) g (mulInvariantVectorField v g)) = _
    rw [hact, mfderiv_mul_left_mulInvariantVectorField])

private def normalizedActionHom (a : Γ) : G →* G :=
  monoidHomOfInvariantFields _ (normalizedAction_smooth a) (by simp) (A a)
    (normalizedAction_invariant A hA a)

/-- The actual linear group automorphism underlying a coframe-affine symmetry.
Its value is the original action normalized by the image of the identity. -/
def coframeActionAut (a : Γ) : MulAut G :=
  MulEquiv.ofBijective (normalizedActionHom A hA a)
    ((Equiv.mulLeft _).bijective.comp (MulAction.bijective a))

/-- The constructed automorphism is tied to the original action map. -/
theorem coframeActionAut_apply (a : Γ) (g : G) :
    coframeActionAut A hA a g = (a • (1 : G))⁻¹ * (a • g) := rfl

/-- The actual automorphism is smooth for the original Lie-group atlas. -/
theorem contMDiff_coframeActionAut (a : Γ) :
    ContMDiff I I ∞ (coframeActionAut A hA a) := normalizedAction_smooth a

/-- The actual identity differential is exactly the given constant linear map. -/
theorem homTangentMap_coframeActionAut (a : Γ) :
    homTangentMap (I := I) (I' := I) (coframeActionAut A hA a).toMonoidHom = A a :=
  homTangentMap_monoidHomOfInvariantFields _ (normalizedAction_smooth a) (by simp) (A a)
    (normalizedAction_invariant A hA a)

/-- The constructed automorphisms form a representation. Multiplication is
derived from the original action, without a supplied cocycle or linear law. -/
def coframeActionRepresentation : Γ →* MulAut G where
  toFun := coframeActionAut A hA
  map_one' := by
    ext g
    simp only [coframeActionAut_apply, one_smul, inv_one, one_mul, MulAut.one_apply]
  map_mul' a b := by
    ext g
    change coframeActionAut A hA (a * b) g =
      coframeActionAut A hA a (coframeActionAut A hA b g)
    rw [coframeActionAut_apply A hA b, map_mul, map_inv]
    simp only [coframeActionAut_apply, mul_smul, mul_inv_rev, inv_inv, mul_assoc,
      mul_inv_cancel_left]

/-- The genuine affine representation recovers every original action map. -/
def coframeAffineRepresentation : Γ →* G ⋊[MonoidHom.id (MulAut G)] MulAut G :=
  affineRepresentationOfDevelopment (coframeActionRepresentation A hA) id 1 (by
    intro a g
    change a • g = ((a • (1 : G)) * (coframeActionAut A hA a 1)⁻¹) *
      coframeActionAut A hA a g
    rw [map_one, inv_one, mul_one, coframeActionAut_apply, mul_inv_cancel_left])

/-- The constructed affine element has exactly the given action on points. -/
theorem coframeAffineRepresentation_smul (a : Γ) (g : G) :
    coframeAffineRepresentation A hA a • g = a • g :=
  affineRepresentationOfDevelopment_smul _ _ _ _ a g

/-- The affine linear part is the same constructed smooth automorphism. -/
theorem coframeAffineRepresentation_right (a : Γ) :
    (coframeAffineRepresentation A hA a).right = coframeActionAut A hA a := rfl

/-- Faithfulness of the original point action gives faithfulness of the
constructed affine representation, without faithfulness of its linear part. -/
theorem coframeAffineRepresentation_injective [FaithfulSMul Γ G] :
    Injective (coframeAffineRepresentation A hA) := by
  intro a b hab
  apply eq_of_smul_eq_smul (α := G)
  intro g
  rw [← coframeAffineRepresentation_smul A hA a g,
    ← coframeAffineRepresentation_smul A hA b g, hab]

/-- Equality of actual linear automorphisms is exactly equality of the
original constant coframe transformations. -/
theorem coframeActionAut_eq_iff (a b : Γ) :
    coframeActionAut A hA a = coframeActionAut A hA b ↔ A a = A b := by
  constructor
  · intro hab
    have h := congrArg (fun f : MulAut G =>
      homTangentMap (I := I) (I' := I) f.toMonoidHom) hab
    simpa only [homTangentMap_coframeActionAut] using! h
  · intro hab
    have h := hom_eq_of_homTangentMap_eq
      (coframeActionAut A hA a).toMonoidHom (coframeActionAut A hA b).toMonoidHom
      (contMDiff_coframeActionAut A hA a) (contMDiff_coframeActionAut A hA b)
      (by rw [homTangentMap_coframeActionAut, homTangentMap_coframeActionAut, hab])
    ext g
    exact congrArg (fun f : G →* G => f g) h

/-- The actual automorphism image has precisely the original linear image,
including when the acting group is infinite or its linear action is unfaithful. -/
def coframeActionRangeEquiv : Set.range A ≃ (coframeActionRepresentation A hA).range := by
  let f : Set.range A → (coframeActionRepresentation A hA).range :=
    fun u => (coframeActionRepresentation A hA).rangeRestrict u.property.choose
  apply Equiv.ofBijective f
  constructor
  · intro u v huv
    apply Subtype.ext
    have h := (coframeActionAut_eq_iff A hA _ _).mp (congrArg Subtype.val huv)
    exact u.property.choose_spec.symm.trans (h.trans v.property.choose_spec)
  · intro v
    obtain ⟨a, ha⟩ := v.property
    let u : Set.range A := ⟨A a, a, rfl⟩
    refine ⟨u, Subtype.ext ?_⟩
    exact ((coframeActionAut_eq_iff A hA _ a).mpr u.property.choose_spec).trans ha

/-- The actual linear holonomy image has the exact original cardinality. -/
theorem card_range_coframeActionRepresentation :
    Nat.card (coframeActionRepresentation A hA).range = Nat.card (Set.range A) :=
  Nat.card_congr (coframeActionRangeEquiv A hA).symm

/-- Finite constant coframe transformations give finite actual affine linear
holonomy; no finiteness of the whole acting group is required. -/
theorem finite_range_coframeActionRepresentation [Finite (Set.range A)] :
    Finite (coframeActionRepresentation A hA).range :=
  Finite.of_equiv _ (coframeActionRangeEquiv A hA)

end LieGroup
