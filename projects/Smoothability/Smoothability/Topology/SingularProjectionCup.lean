/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SimplicialProjectionCup
public import Smoothability.Topology.RelativeCohomologyMayerVietoris
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Relative
import all TauCeti.AlgebraicTopology.Cohomology.MayerVietoris
public import Smoothability.Topology.SingularProjectionComparison
import all TauCeti.AlgebraicTopology.Cohomology.Basic
import all TauCeti.AlgebraicTopology.Cohomology.Relative
public import Smoothability.Topology.RelativeCohomologyUnion
import all Smoothability.Topology.RelativeCohomologyUnion
public import Smoothability.Topology.ProjectionCupMayerVietoris

/-! # Original projection cup under comparison and open unions

The original relative cup and ambient projection are compared with actual singular
range and small-singular models. The two-open-union theorem retains the original
restricted pair, projection and supplied class.
-/

public section
noncomputable section

section

open CategoryTheory HomologicalComplex

namespace Smoothability.SimplicialRelativeCup

variable (k : Type) [CommRing k]
local notation "Rₖ" => ModuleCat.of k k

/-- Restricting to an actual open cover preserves and reflects invertibility of
projection cup, with the same original relative class restricted by inclusion. -/
theorem projectionCup_isIso_iff_smallSingular
    (P : TopPair.{0}) {B : TopCat.{0}} (π : P.fst ⟶ B)
    {ι : Type*} (U : ι → Set B) (hU : ∀ i, IsOpen (U i))
    (hcover : ⋃ i, U i = Set.univ)
    (p q n : ℕ) (h : p + q = n)
    (u : simplicialPairCohomology Rₖ Rₖ (TopPair.toSSetPair.obj P) p) :
    let S := B.smallSingularSubcomplex U
    let f := (TopPair.toSSetPair.obj P).restrictι (S.preimage (TopCat.toSSet.map π))
    IsIso (projectionCup k (TopPair.toSSetPair.obj P) (TopCat.toSSet.map π) p q n h u) ↔
      IsIso (projectionCup k _ (S.fromPreimage (TopCat.toSSet.map π)) p q n h
        (simplicialPairCohomologyMap Rₖ Rₖ f p u)) := by
  dsimp only
  have he : (B.smallSingularSubcomplex U).preimage (TopCat.toSSet.map π) =
      P.smallSingularSubcomplex (fun i => π ⁻¹' U i) := by
    exact TopCat.preimage_smallSingularSubcomplex U π
  have hf : IsIso (simplicialPairCohomologyMap Rₖ Rₖ
      ((TopPair.toSSetPair.obj P).restrictι
        ((B.smallSingularSubcomplex U).preimage (TopCat.toSSet.map π))) n) := by
    erw [he]
    exact isIso_relativeSmallCohomologyMap Rₖ Rₖ P (fun i => π ⁻¹' U i)
      (fun i => (hU i).preimage π.hom.continuous)
      (by rw [← Set.preimage_iUnion, hcover, Set.preimage_univ]) n
  have hg : IsIso (homologyMap
      (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ)
        (B.smallSingularSubcomplex U).ι) q) := by
    rw [← TauCeti.smallSingularCohomologyIso_hom Rₖ k Rₖ U hU hcover q]
    infer_instance
  have hπ :
      ((TopPair.toSSetPair.obj P).restrictι
        ((B.smallSingularSubcomplex U).preimage (TopCat.toSSet.map π))).right ≫
          TopCat.toSSet.map π =
        (B.smallSingularSubcomplex U).fromPreimage (TopCat.toSSet.map π) ≫
          (B.smallSingularSubcomplex U).ι := by
    erw [SSetPair.restrictι_right]
    exact (SSet.Subcomplex.fromPreimage_ι _ _).symm
  exact @projectionCup_isIso_iff k _ _ _ _ _ _ _ _ _ hπ p q n h u hf hg

end Smoothability.SimplicialRelativeCup

end

section

open CategoryTheory HomologicalComplex

namespace Smoothability

variable (k : Type) [CommRing k]

local notation "Rₖ" => ModuleCat.of k k

/-- Pulling the restricted class through the preimage comparison is the original
topological excision pullback of the same global class. -/
theorem singularInterPairPreimageMap_cohomology_restrictι
    {E B : TopCat.{0}} (A : Set E) (p : E ⟶ B) (U : Set B) (d : ℕ)
    (u : (TopPair.ofSubset A).singularCohomology Rₖ k Rₖ d) :
    simplicialPairCohomologyMap Rₖ Rₖ (singularInterPairPreimageMap A p U) d
      (simplicialPairCohomologyMap Rₖ Rₖ
        ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrictι
          ((SSet.Subcomplex.range
            (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))).preimage
              (TopCat.toSSet.map p))) d u) =
      TopPair.singularCohomologyMap (TopPair.excisionMap (p ⁻¹' U) A) d u := by
  rw [← ConcreteCategory.comp_apply, ← simplicialPairCohomologyMap_comp,
    singularInterPairPreimageMap_comp_restrictι]

/-- Invertibility of projection cup on the canonical preimage model is equivalent
to bijectivity of the original topological projection cup by the excision pullback
of the supplied global class. All comparison isomorphisms come from original maps. -/
theorem isIso_projectionCup_preimage_iff
    {E B : TopCat.{0}} (A : Set E) (p : E ⟶ B) (U : Set B)
    (d q n : ℕ) (h : d + q = n)
    (u : (TopPair.ofSubset A).singularCohomology Rₖ k Rₖ d) :
    let T : (TopCat.toSSet.obj B).Subcomplex := SSet.Subcomplex.range
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
    let P : SSetPair.{0} := TopPair.toSSetPair.obj (TopPair.ofSubset A)
    let S : P.right.Subcomplex := T.preimage (TopCat.toSSet.map p)
    IsIso (SimplicialRelativeCup.projectionCup k (P.restrict S)
      (T.fromPreimage (TopCat.toSSet.map p)) d q n h
      (simplicialPairCohomologyMap Rₖ Rₖ (P.restrictι S) d u)) ↔
      Function.Bijective
        (fun a : (TopCat.of U).singularCohomology Rₖ k Rₖ q =>
          relativeSingularCup k (TopPair.interPair (p ⁻¹' U) A) d q n h
            (TopPair.singularCohomologyMap (TopPair.excisionMap (p ⁻¹' U) A) d u)
            (TopCat.singularCohomologyMap
              (TopCat.ofHom (p.hom.restrictPreimage U)) q a)) := by
  intro T P S
  let Q : TopPair.{0} := TopPair.interPair (p ⁻¹' U) A
  let f : TopPair.toSSetPair.obj Q ⟶ P.restrict S := singularInterPairPreimageMap A p U
  let i : TopCat.of U ⟶ B := TopCat.ofHom (ContinuousMap.subtypeVal U)
  let g : TopCat.toSSet.obj (TopCat.of U) ⟶ (T : SSet) :=
    SSet.Subcomplex.toRange (TopCat.toSSet.map i)
  let πQ : (TopPair.toSSetPair.obj Q).right ⟶ TopCat.toSSet.obj (TopCat.of U) :=
    TopCat.toSSet.map (TopCat.ofHom (p.hom.restrictPreimage U))
  let πS : (P.restrict S).right ⟶ (T : SSet) :=
    T.fromPreimage (TopCat.toSSet.map p)
  let v : simplicialPairCohomology Rₖ Rₖ (P.restrict S) d :=
    simplicialPairCohomologyMap Rₖ Rₖ (P.restrictι S) d u
  have hfIso : IsIso f := singularInterPairPreimageMap_isIso A p U
  have hf : IsIso (homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
        (SSetPair.chainComplexMap f Rₖ).op) n) :=
    @simplicialPairCohomologyMap_isIso k _ Rₖ Rₖ _ _ f hfIso n
  have hi : Mono i := (TopCat.mono_iff_injective i).mpr (by
    intro x y hxy
    exact Subtype.ext hxy)
  have hsi : Mono (TopCat.toSSet.map i) := Functor.map_mono TopCat.toSSet i
  have hgIso : IsIso g :=
    inferInstanceAs (IsIso (SSet.Subcomplex.toRange (TopCat.toSSet.map i)))
  have hchain : IsIso (SSet.chainComplexMap g Rₖ) :=
    Functor.map_isIso ((SSet.chainComplexFunctor (ModuleCat.{0} k)).obj Rₖ) g
  have hop : IsIso (SSet.chainComplexMap g Rₖ).op := CategoryTheory.isIso_op _
  have hcochain : IsIso (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) g) :=
    Functor.map_isIso (TauCeti.ChainComplex.linearYonedaFunctor k Rₖ) _
  have hg : IsIso (homologyMap
      (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ) g) q) :=
    (quasiIsoAt_iff_isIso_homologyMap _ q).mp (quasiIsoAt_of_isIso _ q)
  have hπ : f.right ≫ πS = πQ ≫ g :=
    singularInterPairPreimageMap_comp_projection A p U
  have hclass : homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
        (SSetPair.chainComplexMap f Rₖ).op) d v =
      TopPair.singularCohomologyMap (TopPair.excisionMap (p ⁻¹' U) A) d u :=
    singularInterPairPreimageMap_cohomology_restrictι k A p U d u
  have hc := SimplicialRelativeCup.projectionCup_isIso_iff k
    f g πQ πS hπ d q n h v (hf := hf) (hg := hg)
  erw [hclass] at hc
  exact hc.trans (SimplicialRelativeCup.isIso_projectionCup_toSSetPair_iff k Q
    (TopCat.ofHom (p.hom.restrictPreimage U)) d q n h
    (TopPair.singularCohomologyMap (TopPair.excisionMap (p ⁻¹' U) A) d u))

end Smoothability

end

section

open CategoryTheory HomologicalComplex

namespace Smoothability

variable (k : Type) [CommRing k]

local notation "Rₖ" => ModuleCat.of k k

/-- Actual pair and base isomorphisms preserving the specified projection preserve
and reflect bijectivity of the original projection cup. -/
theorem relativeSingularCup_projection_bijective_iff_of_isos
    {P Q : TopPair.{0}} {B C : TopCat.{0}}
    (e : P ≅ Q) (b : B ≅ C) (πP : P.fst ⟶ B) (πQ : Q.fst ⟶ C)
    (hπ : TopPair.Hom.fst e.hom ≫ πQ = πP ≫ b.hom)
    (d q n : ℕ) (h : d + q = n)
    (u : Q.singularCohomology Rₖ k Rₖ d) :
    Function.Bijective (fun a : B.singularCohomology Rₖ k Rₖ q =>
      relativeSingularCup k P d q n h (TopPair.singularCohomologyMap e.hom d u)
        (TopCat.singularCohomologyMap πP q a)) ↔
    Function.Bijective (fun a : C.singularCohomology Rₖ k Rₖ q =>
      relativeSingularCup k Q d q n h u (TopCat.singularCohomologyMap πQ q a)) := by
  have hs : (TopPair.toSSetPair.map e.hom).right ≫ TopCat.toSSet.map πQ =
      TopCat.toSSet.map πP ≫ TopCat.toSSet.map b.hom := by
    rw [TopPair.toSSetPair_map_right]
    erw [← Functor.map_comp, hπ, Functor.map_comp]
  have hf : IsIso (homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor k Rₖ).map
        (SSetPair.chainComplexMap (TopPair.toSSetPair.map e.hom) Rₖ).op) n) := by
    change IsIso (TopPair.singularCohomologyMap e.hom n)
    exact Functor.map_isIso (TopPair.singularCohomologyFunctor Rₖ k Rₖ n) e.hom.op
  have hg : IsIso (homologyMap
      (SSet.cochainComplexMap (R := Rₖ) (k := k) (M := Rₖ)
        (TopCat.toSSet.map b.hom)) q) := by
    change IsIso (TopCat.singularCohomologyMap b.hom q)
    exact Functor.map_isIso (TauCeti.singularCohomologyFunctor Rₖ k Rₖ q) b.hom.op
  have hi := SimplicialRelativeCup.projectionCup_isIso_iff k
    (TopPair.toSSetPair.map e.hom) (TopCat.toSSet.map b.hom)
    (TopCat.toSSet.map πP) (TopCat.toSSet.map πQ) hs d q n h u
    (hf := hf) (hg := hg)
  exact (SimplicialRelativeCup.isIso_projectionCup_toSSetPair_iff k P πP d q n h
    (TopPair.singularCohomologyMap e.hom d u)).symm.trans
      (hi.symm.trans
        (SimplicialRelativeCup.isIso_projectionCup_toSSetPair_iff k Q πQ d q n h u))

/-- Flattening the original total-space restriction and its base commutes with
the actual projection restricted twice. -/
theorem interPairNestedIso_comp_restrictPreimage
    {E B : TopCat.{0}} (A : Set E) (p : E ⟶ B)
    {U W : Set B} (hUW : U ⊆ W) :
    TopPair.Hom.fst (interPairNestedIso A (Set.preimage_mono hUW)).hom ≫
        TopCat.ofHom (p.hom.restrictPreimage U) =
      TopCat.ofHom ((p.hom.restrictPreimage W).restrictPreimage
        (Subtype.val ⁻¹' U : Set W)) ≫
      (TopCat.isoOfHomeo
        (X := TopCat.of (Subtype.val ⁻¹' U : Set W)) (Y := TopCat.of U)
        (nestedSubsetHomeomorph (X := B) hUW)).hom := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change p (TopPair.Hom.fst
      (interPairNestedIso A (Set.preimage_mono hUW)).hom x).val = p x.val.val
  exact congrArg p (interPairNestedIso_hom_fst_apply A (Set.preimage_mono hUW) x)

/-- Cup over a subset of a restricted base is bijective exactly when the original
cup over that subset is bijective. The class on both sides is the actual restriction
of the supplied class over the larger original subset. -/
theorem relativeSingularCup_nested_restrictPreimage_bijective_iff
    {E B : TopCat.{0}} (A : Set E) (p : E ⟶ B)
    {U W : Set B} (hUW : U ⊆ W) (d q n : ℕ) (h : d + q = n)
    (u : (TopPair.interPair (p ⁻¹' W) A).singularCohomology Rₖ k Rₖ d) :
    let pW : TopCat.of (p ⁻¹' W) ⟶ TopCat.of W :=
      TopCat.ofHom (p.hom.restrictPreimage W)
    let AW : Set (p ⁻¹' W) := Subtype.val ⁻¹' A
    let UW : Set W := Subtype.val ⁻¹' U
    Function.Bijective
      (fun a : (TopCat.of UW).singularCohomology Rₖ k Rₖ q =>
        relativeSingularCup k (TopPair.interPair (pW ⁻¹' UW) AW) d q n h
          (TopPair.singularCohomologyMap (TopPair.excisionMap (pW ⁻¹' UW) AW) d u)
          (TopCat.singularCohomologyMap (TopCat.ofHom (pW.hom.restrictPreimage UW)) q a)) ↔
    Function.Bijective
      (fun a : (TopCat.of U).singularCohomology Rₖ k Rₖ q =>
        relativeSingularCup k (TopPair.interPair (p ⁻¹' U) A) d q n h
          (TopPair.singularCohomologyMap (interPairInclusion A (Set.preimage_mono hUW)) d u)
          (TopCat.singularCohomologyMap (TopCat.ofHom (p.hom.restrictPreimage U)) q a)) := by
  intro pW AW UW
  let e : TopPair.interPair (pW ⁻¹' UW) AW ≅ TopPair.interPair (p ⁻¹' U) A :=
    interPairNestedIso A (Set.preimage_mono hUW)
  let b : TopCat.of UW ≅ TopCat.of U :=
    TopCat.isoOfHomeo (nestedSubsetHomeomorph (X := B) hUW)
  let uU : (TopPair.interPair (p ⁻¹' U) A).singularCohomology Rₖ k Rₖ d :=
    TopPair.singularCohomologyMap (interPairInclusion A (Set.preimage_mono hUW)) d u
  have hπ : TopPair.Hom.fst e.hom ≫ TopCat.ofHom (p.hom.restrictPreimage U) =
      TopCat.ofHom (pW.hom.restrictPreimage UW) ≫ b.hom :=
    interPairNestedIso_comp_restrictPreimage A p hUW
  have hclass : TopPair.singularCohomologyMap e.hom d uU =
      TopPair.singularCohomologyMap (TopPair.excisionMap (pW ⁻¹' UW) AW) d u := by
    change TopPair.singularCohomologyMap
      (interPairNestedIso A (Set.preimage_mono hUW)).hom d
      (TopPair.singularCohomologyMap (interPairInclusion A (Set.preimage_mono hUW)) d u) = _
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
      interPairNestedIso_hom_comp_inclusion]
    rfl
  have hc := relativeSingularCup_projection_bijective_iff_of_isos k e b
    (TopCat.ofHom (pW.hom.restrictPreimage UW))
    (TopCat.ofHom (p.hom.restrictPreimage U)) hπ d q n h uU
  erw [hclass] at hc
  exact hc

end Smoothability

end

section

open CategoryTheory
open Smoothability.SimplicialRelativeCup
open Smoothability.ThomProjectionMayerVietoris

namespace Smoothability

variable (k : Type) [CommRing k] {E B : TopCat.{0}} (A : Set E) (π : E ⟶ B)
  (u : (TopPair.ofSubset A).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 4)

local notation "Rₖ" => ModuleCat.of k k
local notation "cupOn" => fun (W : Set B) (q : ℕ) =>
  (fun a : (TopCat.of W).singularCohomology Rₖ k Rₖ q =>
    relativeSingularCup k (TopPair.interPair (π ⁻¹' W) A) 4 q (4 + q) rfl
      (TopPair.singularCohomologyMap (TopPair.excisionMap (π ⁻¹' W) A) 4 u)
      (TopCat.singularCohomologyMap (TopCat.ofHom (π.hom.restrictPreimage W)) q a))

/-- Original projection cup glues over two open subsets that cover the base.
The overlap vanishing is in the actual relative cohomology of the original pair. -/
theorem relativeSingularCup_projection_bijective_openCover
    (U V : Set B) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ)
    (n : ℕ)
    (hI : ∀ q ≤ n, Function.Bijective (cupOn (U ∩ V) q))
    (h₁ : ∀ q ≤ n, Function.Bijective (cupOn U q))
    (h₂ : ∀ q ≤ n, Function.Bijective (cupOn V q))
    (hvan : Subsingleton
      ((TopPair.interPair (π ⁻¹' (U ∩ V)) A).singularCohomology Rₖ k Rₖ 3)) :
    ∀ q ≤ n, Function.Bijective (fun a : B.singularCohomology Rₖ k Rₖ q =>
      relativeSingularCup k (TopPair.ofSubset A) 4 q (4 + q) rfl u
        (TopCat.singularCohomologyMap π q a)) := by
  have hc : (⋃ i : Fin 2, (![U, V] i : Set B)) = Set.univ := by
    rw [TauCeti.iUnion_vecCons]
    exact hcover
  have hi (W : Set B) (j : ℕ) :=
    isIso_projectionCup_preimage_iff k A π W 4 j (4 + j) rfl u
  have hsmall := isIso_projectionCup_preimage_of_bicartSq k
    (TopPair.toSSetPair.obj (TopPair.ofSubset A)) (TopCat.toSSet.map π)
    (TopCat.singularRange_bicart U V) u n
    (fun j hj => (hi (U ∩ V) j).mpr (hI j hj))
    (fun j hj => (hi U j).mpr (h₁ j hj))
    (fun j hj => (hi V j).mpr (h₂ j hj))
  have hz : Subsingleton (simplicialPairCohomology Rₖ Rₖ
      ((TopPair.toSSetPair.obj (TopPair.ofSubset A)).restrict
        ((SSet.Subcomplex.range (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V))))).preimage
            (TopCat.toSSet.map π))) 3) := by
    have := hvan
    let c := simplicialPairCohomologyMap Rₖ Rₖ
      (singularInterPairPreimageMap A π (U ∩ V)) 3
    have : IsIso c := simplicialPairCohomologyMap_isIso Rₖ Rₖ
      (singularInterPairPreimageMap A π (U ∩ V)) 3
    exact (asIso c).toLinearEquiv.injective.subsingleton
  intro q hq
  apply (isIso_projectionCup_toSSetPair_iff k (TopPair.ofSubset A) π
    4 q (4 + q) rfl u).mp
  apply (projectionCup_isIso_iff_smallSingular k (TopPair.ofSubset A) π
    ![U, V] (TauCeti.isOpen_vecCons hU hV) hc 4 q (4 + q) rfl u).mpr
  exact hsmall hz q hq

end Smoothability

end

section

open CategoryTheory

namespace Smoothability

variable (k : Type) [CommRing k] {E B : TopCat.{0}} (A : Set E) (π : E ⟶ B)
  (U V : Set B)
  (u : (TopPair.interPair (π ⁻¹' (U ∪ V)) A).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) 4)

local notation "Rₖ" => ModuleCat.of k k
local notation "cupOn" => fun (S : Set B) (hS : Set.Subset S (Set.union U V)) (q : ℕ) =>
  (fun a : (TopCat.of S).singularCohomology Rₖ k Rₖ q =>
    relativeSingularCup k (TopPair.interPair (π ⁻¹' S) A) 4 q (4 + q) rfl
      (TopPair.singularCohomologyMap (interPairInclusion A (Set.preimage_mono hS)) 4 u)
      (TopCat.singularCohomologyMap (TopCat.ofHom (π.hom.restrictPreimage S)) q a))

/-- Projection cup glues on the original union; the finite-cover argument does not
need the union to be the entire ambient base. -/
theorem relativeSingularCup_projection_bijective_union
    (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (hI : ∀ q ≤ n, Function.Bijective
      (cupOn (U ∩ V) (Set.inter_subset_left.trans Set.subset_union_left) q))
    (h₁ : ∀ q ≤ n, Function.Bijective (cupOn U Set.subset_union_left q))
    (h₂ : ∀ q ≤ n, Function.Bijective (cupOn V Set.subset_union_right q))
    (hvan : Subsingleton
      ((TopPair.interPair (π ⁻¹' (U ∩ V)) A).singularCohomology Rₖ k Rₖ 3)) :
    ∀ q ≤ n, Function.Bijective
      (fun a : (TopCat.of ↥(U ∪ V)).singularCohomology Rₖ k Rₖ q =>
        relativeSingularCup k (TopPair.interPair (π ⁻¹' (U ∪ V)) A)
          4 q (4 + q) rfl u
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (π.hom.restrictPreimage (U ∪ V))) q a)) := by
  let BW := TopCat.of ↥(U ∪ V)
  let EW := TopCat.of (π ⁻¹' (U ∪ V))
  let pW : EW ⟶ BW := TopCat.ofHom (π.hom.restrictPreimage (U ∪ V))
  let AW : Set EW := Subtype.val ⁻¹' A
  let UW : Set BW := Subtype.val ⁻¹' U
  let VW : Set BW := Subtype.val ⁻¹' V
  have hc : UW ∪ VW = Set.univ := by
    ext x
    exact iff_true_intro x.property
  apply relativeSingularCup_projection_bijective_openCover k AW pW u UW VW
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) hc n
  · intro q hq
    exact (relativeSingularCup_nested_restrictPreimage_bijective_iff k A π
      (Set.inter_subset_left.trans Set.subset_union_left : U ∩ V ⊆ U ∪ V)
      4 q (4 + q) rfl u).mpr (hI q hq)
  · intro q hq
    exact (relativeSingularCup_nested_restrictPreimage_bijective_iff k A π
      (Set.subset_union_left : U ⊆ U ∪ V) 4 q (4 + q) rfl u).mpr (h₁ q hq)
  · intro q hq
    exact (relativeSingularCup_nested_restrictPreimage_bijective_iff k A π
      (Set.subset_union_right : V ⊆ U ∪ V) 4 q (4 + q) rfl u).mpr (h₂ q hq)
  · let e := interPairNestedIso A (Set.preimage_mono (f := π)
      (Set.inter_subset_left.trans Set.subset_union_left : U ∩ V ⊆ U ∪ V))
    let c := (TopPair.singularCohomologyFunctor Rₖ k Rₖ 3).mapIso e.op
    refine ⟨fun x y => c.symm.toLinearEquiv.injective ?_⟩
    exact @Subsingleton.elim _ hvan _ _

end Smoothability

end
