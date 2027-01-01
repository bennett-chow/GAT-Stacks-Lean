/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCupEvaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Change of coefficients commutes with the actual relative singular quotient -/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology

namespace Smoothability

variable {R S : Type} [CommRing R] [CommRing S]
variable (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S) [F.Additive] [PreservesColimits F]
  (M : ModuleCat.{0} R) (P : TopPair.{0})

/-- An additive colimit-preserving coefficient functor commutes with the actual relative
singular chain complex. The isomorphism comes from the original quotient universal property. -/
@[expose] def relativeChainFunctorIso :
    ((F.mapHomologicalComplex (.down ℕ)).obj (P.singularChainComplex M)) ≅
      P.singularChainComplex (F.obj M) :=
  CokernelCofork.mapIsoOfIsColimit
    (CokernelCofork.mapIsColimit (P.cokernelCoforkSingularChainComplex M)
      (P.isColimitCokernelCoforkSingularChainComplex M) (F.mapHomologicalComplex (.down ℕ)))
    (P.isColimitCokernelCoforkSingularChainComplex (F.obj M))
    (Arrow.isoMk
      ((SSet.chainComplexFunctorObjCompMapIso F M).app (TopCat.toSSet.obj P.snd))
      ((SSet.chainComplexFunctorObjCompMapIso F M).app (TopCat.toSSet.obj P.fst))
      ((SSet.chainComplexFunctorObjCompMapIso F M).hom.naturality
        (TopCat.toSSet.map P.map)).symm)

/-- The coefficient comparison is induced by the actual absolute quotient projection. -/
theorem relativeChainFunctorIso_π :
    (F.mapHomologicalComplex (.down ℕ)).map (P.singularChainComplexπ M) ≫
      (relativeChainFunctorIso F M P).hom =
      ((SSet.chainComplexFunctorObjCompMapIso F M).app (TopCat.toSSet.obj P.fst)).hom ≫
        P.singularChainComplexπ (F.obj M) := by
  have h := CokernelCofork.π_mapOfIsColimit
    (CokernelCofork.mapIsColimit (P.cokernelCoforkSingularChainComplex M)
      (P.isColimitCokernelCoforkSingularChainComplex M) (F.mapHomologicalComplex (.down ℕ)))
    (P.cokernelCoforkSingularChainComplex (F.obj M))
    (Arrow.isoMk
      ((SSet.chainComplexFunctorObjCompMapIso F M).app (TopCat.toSSet.obj P.snd))
      ((SSet.chainComplexFunctorObjCompMapIso F M).app (TopCat.toSSet.obj P.fst))
      ((SSet.chainComplexFunctorObjCompMapIso F M).hom.naturality
        (TopCat.toSSet.map P.map)).symm).hom
  change (F.mapHomologicalComplex (.down ℕ)).map (P.singularChainComplexπ M) ≫
    (relativeChainFunctorIso F M P).hom = _ at h
  exact h

/-- The comparison commutes with every actual continuous map of pairs. -/
theorem relativeChainFunctorIso_naturality {Q : TopPair.{0}} (f : P ⟶ Q) :
    (F.mapHomologicalComplex (.down ℕ)).map (TopPair.singularChainComplexMap f M) ≫
      (relativeChainFunctorIso F M Q).hom =
      (relativeChainFunctorIso F M P).hom ≫
        TopPair.singularChainComplexMap f (F.obj M) := by
  let G := F.mapHomologicalComplex (.down ℕ)
  have hG := congrArg G.map (TopPair.singularChainComplexπ_pair_naturality f M)
  erw [G.map_comp, G.map_comp] at hG
  have hP := relativeChainFunctorIso_π F M P
  have hQ := relativeChainFunctorIso_π F M Q
  have hA := (SSet.chainComplexFunctorObjCompMapIso F M).hom.naturality
    (TopCat.toSSet.map (TopPair.Hom.fst f))
  rw [← cancel_epi (G.map (P.singularChainComplexπ M))]
  change G.map (P.singularChainComplexπ M) ≫ G.map _ ≫ _ = _
  erw [← Category.assoc, ← hG, Category.assoc, hQ,
    ← Category.assoc]
  erw [hA, Category.assoc, TopPair.singularChainComplexπ_pair_naturality,
    ← Category.assoc, ← hP, Category.assoc]

end Smoothability
