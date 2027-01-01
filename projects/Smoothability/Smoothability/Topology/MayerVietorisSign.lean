/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris

/-! # The sign of the actual Mayer--Vietoris boundary under exchange of pieces -/

public section
noncomputable section

open CategoryTheory Limits

attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
  {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
  {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

set_option backward.isDefEq.respectTransparency false in
/-- Exchanging the two pieces negates the actual connecting morphism. The sign
comes from the minus sign in the overlap-to-pieces chain map. -/
theorem mayerVietorisδ_flip (sq : IsPushout t l r b) [Mono t] [Mono l]
    (n m : ℕ) (h : m + 1 = n) :
    mayerVietorisδ R sq.flip n m h = -mayerVietorisδ R sq n m h := by
  let ψ : (sq.map ((chainComplexFunctor C).obj R)).shortComplex ⟶
      (sq.flip.map ((chainComplexFunctor C).obj R)).shortComplex :=
    { τ₁ := -(𝟙 (X₁.chainComplex R))
      τ₂ := biprod.lift biprod.snd biprod.fst
      τ₃ := 𝟙 (X₄.chainComplex R)
      comm₁₂ := by
        dsimp only [CommSq.shortComplex]
        apply biprod.hom_ext <;> simp
      comm₂₃ := by
        change biprod.lift biprod.snd biprod.fst ≫
            biprod.desc (chainComplexMap b R) (chainComplexMap r R) =
          biprod.desc (chainComplexMap r R) (chainComplexMap b R) ≫ 𝟙 _
        apply biprod.hom_ext' <;> simp }
  have hn := HomologicalComplex.HomologySequence.δ_naturality ψ
    (shortExact_mayerVietorisShortComplex R sq)
    (shortExact_mayerVietorisShortComplex R sq.flip) n m h
  dsimp only [ψ, CommSq.shortComplex] at hn
  rw [mayerVietorisδ_def R sq.flip n m h, mayerVietorisδ_def R sq n m h]
  simpa only [HomologicalComplex.homologyMap_neg, HomologicalComplex.homologyMap_id,
    Preadditive.comp_neg, Category.comp_id, Category.id_comp] using hn.symm

end SSet
