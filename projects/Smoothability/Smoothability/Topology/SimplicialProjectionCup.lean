/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SimplicialRelativeCup
import all TauCeti.AlgebraicTopology.Cohomology.Basic

/-! # Projection cup: naturality and cohomology comparison

The relative class is cupped with pullback along the specified ambient projection.
-/

public section
noncomputable section

section

open CategoryTheory HomologicalComplex

namespace Smoothability.SimplicialRelativeCup

variable (k : Type) [CommRing k]

local notation "Rₖ" => ModuleCat.of k k

/-- Pullback of the original projection cup agrees with projection cup of the pullbacks. -/
theorem relativeCup_projection_naturality
    {P Q : SSetPair.{0}} {B C : SSet.{0}}
    (f : P ⟶ Q) (g : B ⟶ C) (πP : P.right ⟶ B) (πQ : Q.right ⟶ C)
    (hπ : f.right ≫ πQ = πP ≫ g)
    (p q n : ℕ) (h : p + q = n)
    (u : ((Q.chainComplex Rₖ).linearYonedaObj k Rₖ).homology p)
    (a : ((C.chainComplex Rₖ).linearYonedaObj k Rₖ).homology q) :
    homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
        (SSetPair.chainComplexMap f Rₖ).op) n
      (relativeCup k Q p q n h u
        (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) πQ) q a)) =
      relativeCup k P p q n h
        (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
          (SSetPair.chainComplexMap f Rₖ).op) p u)
        (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) πP) q
          (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) g) q a)) := by
  have hmap :
      homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) πQ) q ≫
          homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) f.right) q =
        homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) g) q ≫
          homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) πP) q := by
    rw [← homologyMap_comp, ← SSet.cochainComplexMap_comp, hπ,
      SSet.cochainComplexMap_comp, homologyMap_comp]
  have ha := ConcreteCategory.congr_hom hmap a
  simp only [ConcreteCategory.comp_apply] at ha
  have hcup := relativeCup_naturality k P f p q n h u
    (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) πQ) q a)
  exact hcup.symm.trans (congrArg
    (relativeCup k P p q n h
      (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
        (SSetPair.chainComplexMap f Rₖ).op) p u)) ha)

/-- Projection cup by a fixed original relative class, as a morphism of cohomology modules. -/
@[expose] def projectionCup (P : SSetPair.{0}) {B : SSet.{0}} (π : P.right ⟶ B)
    (p q n : ℕ) (h : p + q = n)
    (u : ((P.chainComplex Rₖ).linearYonedaObj k Rₖ).homology p) :
    ((B.chainComplex Rₖ).linearYonedaObj k Rₖ).homology q ⟶
      ((P.chainComplex Rₖ).linearYonedaObj k Rₖ).homology n :=
  homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) π) q ≫
    ModuleCat.ofHom (relativeCup k P p q n h u)

/-- The bundled map uses the original relative cup and the specified ambient projection. -/
@[simp] theorem projectionCup_apply (P : SSetPair.{0}) {B : SSet.{0}} (π : P.right ⟶ B)
    (p q n : ℕ) (h : p + q = n)
    (u : ((P.chainComplex Rₖ).linearYonedaObj k Rₖ).homology p)
    (a : ((B.chainComplex Rₖ).linearYonedaObj k Rₖ).homology q) :
    projectionCup k P π p q n h u a = relativeCup k P p q n h u
      (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) π) q a) := rfl

/-- Projection cup gives the commuting square of actual cohomology morphisms. -/
theorem projectionCup_naturality
    {P Q : SSetPair.{0}} {B C : SSet.{0}}
    (f : P ⟶ Q) (g : B ⟶ C) (πP : P.right ⟶ B) (πQ : Q.right ⟶ C)
    (hπ : f.right ≫ πQ = πP ≫ g)
    (p q n : ℕ) (h : p + q = n)
    (u : ((Q.chainComplex Rₖ).linearYonedaObj k Rₖ).homology p) :
    projectionCup k Q πQ p q n h u ≫
        homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
          (SSetPair.chainComplexMap f Rₖ).op) n =
      homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) g) q ≫
        projectionCup k P πP p q n h
          (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
            (SSetPair.chainComplexMap f Rₖ).op) p u) := by
  ext a
  exact relativeCup_projection_naturality k f g πP πQ hπ p q n h u a

/-- A square inducing cohomology isomorphisms preserves and reflects invertibility
of the original projection-cup morphism. The pair map itself need not be an isomorphism. -/
theorem projectionCup_isIso_iff
    {P Q : SSetPair.{0}} {B C : SSet.{0}}
    (f : P ⟶ Q) (g : B ⟶ C) (πP : P.right ⟶ B) (πQ : Q.right ⟶ C)
    (hπ : f.right ≫ πQ = πP ≫ g)
    (p q n : ℕ) (h : p + q = n)
    (u : ((Q.chainComplex Rₖ).linearYonedaObj k Rₖ).homology p)
    [hf : IsIso (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k k)).map
      (SSetPair.chainComplexMap f (ModuleCat.of k k)).op) n)]
    [hg : IsIso (homologyMap
      (SSet.cochainComplexMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) g) q)] :
    IsIso (projectionCup k Q πQ p q n h u) ↔
      IsIso (projectionCup k P πP p q n h
        (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
          (SSetPair.chainComplexMap f Rₖ).op) p u)) := by
  have hright := @isIso_comp_right_iff (ModuleCat k) _ _ _ _
    (projectionCup k Q πQ p q n h u)
    (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
      (SSetPair.chainComplexMap f Rₖ).op) n) hf
  have hleft := @isIso_comp_left_iff (ModuleCat k) _ _ _ _
    (homologyMap (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) g) q)
    (projectionCup k P πP p q n h
      (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
        (SSetPair.chainComplexMap f Rₖ).op) p u)) hg
  rw [← hright, projectionCup_naturality k f g πP πQ hπ p q n h u]
  exact hleft

/-- On singular pairs this is the original topological cup with the specified projection. -/
theorem projectionCup_toSSetPair_apply (P : TopPair.{0}) {B : TopCat.{0}}
    (π : P.fst ⟶ B) (p q n : ℕ) (h : p + q = n)
    (u : P.singularCohomology Rₖ k Rₖ p)
    (a : B.singularCohomology Rₖ k Rₖ q) :
    projectionCup k (TopPair.toSSetPair.obj P) (TopCat.toSSet.map π) p q n h u a =
      relativeSingularCup k P p q n h u (TopCat.singularCohomologyMap π q a) := by
  exact relativeCup_toSSetPair k P p q n h u _

/-- Invertibility of singular projection cup is bijectivity of the original topological map. -/
theorem isIso_projectionCup_toSSetPair_iff (P : TopPair.{0}) {B : TopCat.{0}}
    (π : P.fst ⟶ B) (p q n : ℕ) (h : p + q = n)
    (u : P.singularCohomology Rₖ k Rₖ p) :
    IsIso (projectionCup k (TopPair.toSSetPair.obj P) (TopCat.toSSet.map π) p q n h u) ↔
      Function.Bijective (fun a : B.singularCohomology Rₖ k Rₖ q =>
        relativeSingularCup k P p q n h u (TopCat.singularCohomologyMap π q a)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have he : (projectionCup k (TopPair.toSSetPair.obj P) (TopCat.toSSet.map π) p q n h u :
      B.singularCohomology Rₖ k Rₖ q → P.singularCohomology Rₖ k Rₖ n) =
      (fun a => relativeSingularCup k P p q n h u
        (TopCat.singularCohomologyMap π q a)) := by
    funext a
    exact projectionCup_toSSetPair_apply k P π p q n h u a
  exact he ▸ Iff.rfl

end Smoothability.SimplicialRelativeCup

end
