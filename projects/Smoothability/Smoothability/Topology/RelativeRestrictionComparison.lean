/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeHomologyMVComparison
/-! # Low-degree homology comparison on unions of actual restricted simplicial pairs. -/
public section
open CategoryTheory Limits
noncomputable section
universe w
namespace Smoothability

/-- Restricting a pair map commutes with the inclusions between nested subcomplexes. -/
theorem simplicialPairRestrictMap_naturality {P Q : SSetPair.{w}} (f : P ⟶ Q)
    {A B : P.right.Subcomplex} {A' B' : Q.right.Subcomplex}
    (hA : A ≤ A'.preimage f.right) (hB : B ≤ B'.preimage f.right)
    (hAB : A ≤ B) (hAB' : A' ≤ B') :
    SSetPair.restrictMap f hA ≫ simplicialPairRestrictionMap Q hAB' =
      simplicialPairRestrictionMap P hAB ≫ SSetPair.restrictMap f hB := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext n x
    apply Subtype.ext
    change ((SSetPair.restrictMap f hA).left.app n x).val =
      ((SSetPair.restrictMap f hB).left.app n
        ((simplicialPairRestrictionMap P hAB).left.app n x)).val
    rw [SSetPair.restrictMap_left_app_coe, SSetPair.restrictMap_left_app_coe]
    rfl
  · ext n x
    apply Subtype.ext
    change ((SSetPair.restrictMap f hA).right.app n x).val =
      ((SSetPair.restrictMap f hB).right.app n
        ((simplicialPairRestrictionMap P hAB).right.app n x)).val
    rw [SSetPair.restrictMap_right_app_coe, SSetPair.restrictMap_right_app_coe]
    rfl

/-- Local isomorphisms through degree n on two pieces and their overlap imply the union map
is an isomorphism in degree n. Every map is induced by the original map of pairs. -/
theorem isIso_relativeHomology_restrict_union {k : Type w} [CommRing k]
    (R : ModuleCat.{w} k) {P Q : SSetPair.{w}} (f : P ⟶ Q)
    {A₁ A₂ A₃ A₄ : P.right.Subcomplex} {B₁ B₂ B₃ B₄ : Q.right.Subcomplex}
    (sqA : SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄)
    (sqB : SSet.Subcomplex.BicartSq B₁ B₂ B₃ B₄)
    (h₁ : A₁ ≤ B₁.preimage f.right) (h₂ : A₂ ≤ B₂.preimage f.right)
    (h₃ : A₃ ≤ B₃.preimage f.right) (h₄ : A₄ ≤ B₄.preimage f.right) (n : ℕ)
    (hi₁ : ∀ q ≤ n, IsIso (SSetPair.homologyMap (SSetPair.restrictMap f h₁) R q))
    (hi₂ : ∀ q ≤ n, IsIso (SSetPair.homologyMap (SSetPair.restrictMap f h₂) R q))
    (hi₃ : ∀ q ≤ n, IsIso (SSetPair.homologyMap (SSetPair.restrictMap f h₃) R q)) :
    IsIso (SSetPair.homologyMap (SSetPair.restrictMap f h₄) R n) := by
  exact isIso_relativeHomologyMap_of_mayerVietoris R
    (simplicialPairRestriction_isPushout_left P sqA)
    (simplicialPairRestriction_isPushout_right P sqA)
    (simplicialPairRestriction_isPushout_left Q sqB)
    (simplicialPairRestriction_isPushout_right Q sqB)
    (SSetPair.restrictMap f h₁) (SSetPair.restrictMap f h₂)
    (SSetPair.restrictMap f h₃) (SSetPair.restrictMap f h₄)
    (simplicialPairRestrictMap_naturality f h₁ h₂ sqA.le₁₂ sqB.le₁₂).symm
    (simplicialPairRestrictMap_naturality f h₁ h₃ sqA.le₁₃ sqB.le₁₃).symm
    (simplicialPairRestrictMap_naturality f h₂ h₄ sqA.le₂₄ sqB.le₂₄).symm
    (simplicialPairRestrictMap_naturality f h₃ h₄ sqA.le₃₄ sqB.le₃₄).symm
    n hi₁ hi₂ hi₃
end Smoothability
