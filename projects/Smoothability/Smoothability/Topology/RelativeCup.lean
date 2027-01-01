/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SingularIntegerCup
public import TauCeti.AlgebraicTopology.Cohomology.Relative

/-! # Relative singular cup products from the original Alexander--Whitney diagonal

The first factor is relative and the second is absolute. The diagonal descends
through the actual quotient complex because a simplex in the subspace has its
front face in that subspace. Naturality of the absolute diagonal proves this
without replacing the original singular complexes.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

namespace Smoothability

variable (k : Type) [CommRing k] (P : TopPair.{0})

/-- Tensoring a zero chain map with any chain map gives the zero chain map. -/
theorem moduleChainTensor_zero_left
    {A B C D : ChainComplex (ModuleCat.{0} k) ℕ} (g : B ⟶ D) :
    (0 : A ⟶ C) ⊗ₘ g = 0 := by
  change HomologicalComplex.tensorHom (0 : A ⟶ C) g = 0
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j h
  simp [HomologicalComplex.tensorHom]

/-- The absolute diagonal followed by quotienting its first factor kills subspace chains. -/
theorem relativeAlexanderWhitney_condition :
    SSet.chainComplexMap (TopCat.toSSet.map P.map) (ModuleCat.of k k) ≫
      P.fst.alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv ≫
        (P.singularChainComplexπ (ModuleCat.of k k) ⊗ₘ 𝟙 _) = 0 := by
  erw [← Category.assoc, TopCat.alexanderWhitneyDiagonal_naturality
    (R := ModuleCat.of k k) (S := ModuleCat.of k k) (T := ModuleCat.of k k), Category.assoc,
    tensorHom_comp_tensorHom, P.chainComplexMap_comp_singularChainComplexπ]
  erw [moduleChainTensor_zero_left k, comp_zero]

/-- The actual relative Alexander--Whitney coaction, obtained by the quotient universal property. -/
@[expose] def relativeAlexanderWhitney :
    P.singularChainComplex (ModuleCat.of k k) ⟶
      P.singularChainComplex (ModuleCat.of k k) ⊗
        (TopCat.toSSet.obj P.fst).chainComplex (ModuleCat.of k k) :=
  (CokernelCofork.IsColimit.desc'
    (P.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of k k))
    (P.fst.alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv ≫
      (P.singularChainComplexπ (ModuleCat.of k k) ⊗ₘ 𝟙 _))
    (relativeAlexanderWhitney_condition k P)).val

/-- The relative diagonal retains the original absolute diagonal after the quotient map. -/
theorem singularChainComplexπ_relativeAlexanderWhitney :
    P.singularChainComplexπ (ModuleCat.of k k) ≫ relativeAlexanderWhitney k P =
      P.fst.alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv ≫
        (P.singularChainComplexπ (ModuleCat.of k k) ⊗ₘ 𝟙 _) :=
  (CokernelCofork.IsColimit.desc'
    (P.isColimitCokernelCoforkSingularChainComplex (ModuleCat.of k k)) _
    (relativeAlexanderWhitney_condition k P)).property

/-- Relative cup product with an absolute class, on the original singular cohomology objects. -/
@[expose] def relativeSingularCup (p q n : ℕ) (h : p + q = n) :
    P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p →ₗ[k]
      P.fst.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q →ₗ[k]
        P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
  TauCeti.ChainComplex.cup k (relativeAlexanderWhitney k P)
    (λ_ (ModuleCat.of k k)).hom p q n h

/-- Forgetting the relative condition carries the original relative cup to the absolute cup. -/
theorem relativeSingularCup_absolute (p q n : ℕ) (h : p + q = n)
    (a : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : P.fst.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) n
      (relativeSingularCup k P p q n h a b) =
    P.fst.singularCup k (λ_ (ModuleCat.of k k)).inv (λ_ (ModuleCat.of k k)).hom p q n h
      (P.singularCohomologyπ (ModuleCat.of k k) k (ModuleCat.of k k) p a) b := by
  have he := TauCeti.ChainComplex.cup_naturality
    (M := ModuleCat.of k k) (N := ModuleCat.of k k) (P := ModuleCat.of k k)
    (relativeAlexanderWhitney k P)
    (λ_ (ModuleCat.of k k)).hom
    (P.fst.alexanderWhitneyDiagonal (λ_ (ModuleCat.of k k)).inv)
    (P.singularChainComplexπ (ModuleCat.of k k))
    (P.singularChainComplexπ (ModuleCat.of k k)) (𝟙 _)
    (singularChainComplexπ_relativeAlexanderWhitney k P) p q n h a b
  simp only [op_id] at he
  erw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id, ModuleCat.id_apply] at he
  rw [TauCeti.singularCup_def]
  exact he.symm

/-- The relative diagonal is natural under the original maps of topological pairs. -/
theorem relativeAlexanderWhitney_naturality {Q : TopPair.{0}} (f : P ⟶ Q) :
    TopPair.singularChainComplexMap f (ModuleCat.of k k) ≫ relativeAlexanderWhitney k Q =
      relativeAlexanderWhitney k P ≫
        (TopPair.singularChainComplexMap f (ModuleCat.of k k) ⊗ₘ
          SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) (ModuleCat.of k k)) := by
  apply (cancel_epi (P.singularChainComplexπ (ModuleCat.of k k))).mp
  erw [← Category.assoc, ← TopPair.singularChainComplexπ_pair_naturality, Category.assoc,
    singularChainComplexπ_relativeAlexanderWhitney, ← Category.assoc]
  erw [TopCat.alexanderWhitneyDiagonal_naturality
    (R := ModuleCat.of k k) (S := ModuleCat.of k k) (T := ModuleCat.of k k), Category.assoc,
    tensorHom_comp_tensorHom]
  erw [← Category.assoc, singularChainComplexπ_relativeAlexanderWhitney, Category.assoc,
    tensorHom_comp_tensorHom, ← TopPair.singularChainComplexπ_pair_naturality,
    Category.comp_id]

/-- Relative cup products commute with pullback along the actual maps of pairs. -/
theorem relativeSingularCup_naturality {Q : TopPair.{0}} (f : P ⟶ Q)
    (p q n : ℕ) (h : p + q = n)
    (a : Q.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : Q.fst.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    relativeSingularCup k P p q n h (TopPair.singularCohomologyMap f p a)
      (TopCat.singularCohomologyMap (TopPair.Hom.fst f) q b) =
    TopPair.singularCohomologyMap f n (relativeSingularCup k Q p q n h a b) :=
  TauCeti.ChainComplex.cup_naturality
    (M := ModuleCat.of k k) (N := ModuleCat.of k k) (P := ModuleCat.of k k)
    (relativeAlexanderWhitney k Q) (λ_ (ModuleCat.of k k)).hom
    (relativeAlexanderWhitney k P) (TopPair.singularChainComplexMap f (ModuleCat.of k k))
    (TopPair.singularChainComplexMap f (ModuleCat.of k k))
    (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) (ModuleCat.of k k))
    (relativeAlexanderWhitney_naturality k P f) p q n h a b

end Smoothability
