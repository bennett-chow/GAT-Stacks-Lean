/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import GenericProjectivePoint
import RelativeGraph
import CoordinateFinal

/-! # The Zariski fiber at a point with normal Noetherian local ring

The fraction-field point gives homogeneous coordinates over the local
ring. Its closure in projective space over that ring has preconnected
closed fiber. The proper comparison map carries this fiber onto the
fiber of the original projective morphism.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Transfer preconnectedness from the homogeneous coordinate model to the
original morphism, using a generic lift over the actual fraction field. -/
theorem projective_generic_transfer {k ι K : Type} [Field k] [Infinite k] [Finite ι] [Field K]
    {M X : Scheme.{0}} (r : X ⟶ Spec (CommRingCat.of k))
    (j : M ⟶ pullback (relativeBase ι k) r) [IsClosedImmersion j] (p : M ⟶ X)
    (hp : j ≫ pullback.snd (relativeBase ι k) r = p) (x : X)
    [IsNoetherianRing (X.presheaf.stalk x)] [IsDomain (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)] [Algebra (X.presheaf.stalk x) K]
    [IsFractionRing (X.presheaf.stalk x) K] (κ : Spec (CommRingCat.of K) ⟶ M)
    (hκ : κ ≫ p = Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) K)) ≫
      X.fromSpecStalk x)
    (hη : closure ({κ (IsLocalRing.closedPoint K)} : Set M) = Set.univ) :
    _root_.IsPreconnected (p ⁻¹' {x}) := by
  let R := X.presheaf.stalk x
  let B := X.fromSpecStalk x
  let e : k →+* R := (Spec.preimage (B ≫ r)).hom
  have he : B ≫ r = Spec.map (CommRingCat.ofHom e) := (Spec.map_preimage _).symm
  let y := (κ ≫ j) ≫ pullback.fst (relativeBase ι k) r
  have hy : y ≫ relativeBase ι k =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ Spec.map (CommRingCat.ofHom e) := by
    unfold y
    rw [Category.assoc, pullback.condition, ← Category.assoc, Category.assoc κ j, hp, hκ,
      Category.assoc, ← he]
  obtain ⟨ζ, a, h₁, h₂, ha⟩ := generic_projective_point e y hy
  have eq : ζ ≫ projectivePair r B e he ι = κ ≫ j := by
    apply projectivePair_lift _ _ _ _ _ _ h₁
    rw [← Category.assoc, h₂, Category.assoc κ j, hp, hκ]
  let s := projectiveGraph r B e he ι
  have hs : IsProper s := projectiveGraph_proper r B e he
  let z := ζ (IsLocalRing.closedPoint K)
  refine @generic_fiber_transfer _ _ _ _ j inferInstance _ p hp _ hη x s hs z ?_ ?_
  · have hF : s ≫ pullback.fst (pullback.snd (relativeBase ι k) r) B =
        projectivePair r B e he ι := pullback.lift_fst _ _ _
    change (s ≫ pullback.fst (pullback.snd (relativeBase ι k) r) B) z = _
    rw [hF]
    change (ζ ≫ projectivePair r B e he ι) (IsLocalRing.closedPoint K) = _
    exact (congrArg (fun f : Spec (CommRingCat.of K) ⟶ pullback (relativeBase ι k) r =>
      f (IsLocalRing.closedPoint K)) eq).trans (Scheme.Hom.comp_apply κ j _)
  · let : Algebra k R := e.toAlgebra
    have hc := coordinate_closed_fiber k a (IsLocalRing.closedPoint R).asIdeal
      (IsLocalRing.maximalIdeal.isMaximal R)
    rw [coordinateFiber_eq a z ha (IsLocalRing.closedPoint R)
      (IsLocalRing.maximalIdeal.isMaximal R)] at hc
    have hS : s ≫ pullback.snd (pullback.snd (relativeBase ι k) r) B =
        relativeBase ι R := pullback.lift_snd _ _ _
    rw [← hS] at hc
    exact hc

end MMPCheck
