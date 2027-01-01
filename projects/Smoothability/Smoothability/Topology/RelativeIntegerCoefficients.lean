/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeChainFunctor
public import Smoothability.Topology.SingularIntegerHomology

/-! # Integer coefficient change for actual relative singular homology -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology

namespace Smoothability

variable (k : Type) [CommRing k] (P : TopPair.{0})

/-- The relative chain coefficient map induced by the original quotient and scalar map. -/
@[expose] def relativeChainIntegerCastMap :
    P.singularChainComplex (ModuleCat.of ℤ ℤ) ⟶
      ((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.down ℕ)).obj
        (P.singularChainComplex (ModuleCat.of k k)) :=
  ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map (integerCoefficientMap k)).app
    (TopPair.toSSetPair.obj P) ≫
      (relativeChainFunctorIso (ModuleCat.restrictScalars (Int.castRingHom k))
        (ModuleCat.of k k) P).inv

/-- Actual absolute-to-relative projection commutes with integer coefficient change. -/
theorem relativeChainIntegerCastMap_π :
    P.singularChainComplexπ (ModuleCat.of ℤ ℤ) ≫ relativeChainIntegerCastMap k P =
      singularChainIntegerCastMap k P.fst ≫
        ((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.down ℕ)).map
          (P.singularChainComplexπ (ModuleCat.of k k)) := by
  have h := relativeChainFunctorIso_π (ModuleCat.restrictScalars (Int.castRingHom k))
    (ModuleCat.of k k) P
  have hπ := TopPair.singularChainComplexπ_coefficient_naturality P (integerCoefficientMap k)
  rw [TauCeti.singularChainComplexFunctor_map_app] at hπ
  dsimp only [relativeChainIntegerCastMap, singularChainIntegerCastMap]
  erw [← Category.assoc, ← hπ, Category.assoc, Category.assoc]
  congr 1
  apply (cancel_epi ((SSet.chainComplexFunctorObjCompMapIso
    (ModuleCat.restrictScalars (Int.castRingHom k)) (ModuleCat.of k k)).app
      (TopCat.toSSet.obj P.fst)).hom).mp
  erw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]
  rfl

/-- Relative chain coefficient change is natural in every actual map of pairs. -/
theorem relativeChainIntegerCastMap_naturality {Q : TopPair.{0}} (f : P ⟶ Q) :
    TopPair.singularChainComplexMap f (ModuleCat.of ℤ ℤ) ≫ relativeChainIntegerCastMap k Q =
      relativeChainIntegerCastMap k P ≫
        ((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.down ℕ)).map
          (TopPair.singularChainComplexMap f (ModuleCat.of k k)) := by
  have hC := ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map
    (integerCoefficientMap k)).naturality (TopPair.toSSetPair.map f)
  have hI := relativeChainFunctorIso_naturality
    (ModuleCat.restrictScalars (Int.castRingHom k)) (ModuleCat.of k k) P f
  dsimp only [relativeChainIntegerCastMap]
  erw [← Category.assoc, hC, Category.assoc, Category.assoc]
  congr 1
  apply (cancel_epi (relativeChainFunctorIso (ModuleCat.restrictScalars (Int.castRingHom k))
    (ModuleCat.of k k) P).hom).mp
  erw [← Category.assoc, ← hI, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

/-- Integer coefficient change on the original relative homology groups. -/
@[expose] def relativeHomologyIntegerCast (n : ℕ) :
    relativeModuleHomology ℤ P n →+ relativeModuleHomology k P n :=
  ((homologyRestrictIntegerIso k (P.singularChainComplex (ModuleCat.of k k)) n).hom.hom.comp
    (HomologicalComplex.homologyMap (relativeChainIntegerCastMap k P) n).hom).toAddMonoidHom

/-- The coefficient change retains the actual projection of each absolute class. -/
theorem relativeHomologyIntegerCast_absolute (n : ℕ) (u : singularModuleHomology ℤ n P.fst) :
    relativeHomologyIntegerCast k P n (P.singularHomologyπ (ModuleCat.of ℤ ℤ) n u) =
      P.singularHomologyπ (ModuleCat.of k k) n (singularHomologyIntegerCast k P.fst n u) := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (relativeChainIntegerCastMap_π k P)
  erw [HomologicalComplex.homologyMap_comp (P.singularChainComplexπ (ModuleCat.of ℤ ℤ))
    (relativeChainIntegerCastMap k P) n,
    HomologicalComplex.homologyMap_comp (singularChainIntegerCastMap k P.fst)
      (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.down ℕ)).map
        (P.singularChainComplexπ (ModuleCat.of k k))) n] at h
  have hn := homologyRestrictIntegerIso_naturality k _ n
    (P.singularChainComplexπ (ModuleCat.of k k))
  have he := congrArg (fun f => f ≫
    (homologyRestrictIntegerIso k (P.singularChainComplex (ModuleCat.of k k)) n).hom) h
  erw [Category.assoc, Category.assoc, hn, ← Category.assoc] at he
  exact ConcreteCategory.congr_hom he u

/-- Coefficient change commutes with the actual induced relative homology map. -/
theorem relativeHomologyIntegerCast_naturality {Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ)
    (u : relativeModuleHomology ℤ P n) :
    relativeHomologyIntegerCast k Q n
        (TopPair.singularHomologyMap f (ModuleCat.of ℤ ℤ) n u) =
      TopPair.singularHomologyMap f (ModuleCat.of k k) n
        (relativeHomologyIntegerCast k P n u) := by
  have h := congrArg (fun g => HomologicalComplex.homologyMap g n)
    (relativeChainIntegerCastMap_naturality k P f)
  erw [HomologicalComplex.homologyMap_comp (TopPair.singularChainComplexMap f (ModuleCat.of ℤ ℤ))
    (relativeChainIntegerCastMap k Q) n,
    HomologicalComplex.homologyMap_comp (relativeChainIntegerCastMap k P)
      (((ModuleCat.restrictScalars (Int.castRingHom k)).mapHomologicalComplex (.down ℕ)).map
        (TopPair.singularChainComplexMap f (ModuleCat.of k k))) n] at h
  have hn := homologyRestrictIntegerIso_naturality k _ n
    (TopPair.singularChainComplexMap f (ModuleCat.of k k))
  have he := congrArg (fun g => g ≫
    (homologyRestrictIntegerIso k (Q.singularChainComplex (ModuleCat.of k k)) n).hom) h
  erw [Category.assoc, Category.assoc, hn, ← Category.assoc] at he
  exact ConcreteCategory.congr_hom he u

end Smoothability
