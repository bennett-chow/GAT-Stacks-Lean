/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyUnion

/-! # Relative Mayer--Vietoris detection when the preceding overlap group vanishes

The original restrictions to the two pieces are jointly injective if the preceding-degree
relative cohomology of their overlap vanishes. The degree-zero case is handled by injectivity
at the beginning of the cohomology sequence. The proof proceeds from original simplicial-pair
cochains through small singular chains to actual topological open covers and unions.
-/

public section

open CategoryTheory Limits Topology TauCeti.ChainComplex
attribute [local instance] preservesBinaryBiproduct_of_preservesBiproduct
noncomputable section
universe w

namespace Smoothability
variable {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]
variable {P₁ P₂ P₃ P₄ : SSetPair.{w}}
  {t : P₁ ⟶ P₂} {l : P₁ ⟶ P₃} {r : P₂ ⟶ P₄} {b : P₃ ⟶ P₄}

/-- The two restrictions jointly inject when the preceding overlap cohomology is zero. -/
theorem mono_relativeMayerVietorisCohomology_restrictions
    (sqL : IsPushout t.left l.left r.left b.left) [Mono t.left]
    (sqR : IsPushout t.right l.right r.right b.right) [Mono t.right] (n : ℕ)
    (hvan : ∀ q, q + 1 = n → Subsingleton (simplicialPairCohomology R M P₁ q)) :
    Mono (biprod.lift (simplicialPairCohomologyMap R M r n)
      (simplicialPairCohomologyMap R M b n)) := by
  have hS := shortExact_relativeMayerVietorisCochainSequence R M sqL sqR
  cases n with
  | zero =>
    have := hS.mono_f
    have : Mono (HomologicalComplex.homologyMap
        (relativeMayerVietorisCochainSequence R M
          ⟨MorphismProperty.Arrow.Hom.ext sqL.w sqR.w⟩).f 0) :=
      HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 fun i hi => by
        rw [ComplexShape.up_Rel] at hi
        omega
    exact HomologicalComplex.mono_biprod_lift_homologyMap 0
  | succ q =>
    have := hvan q rfl
    apply (hS.biprod_homology_exact₁ q (q + 1) (by simp)).mono_g
    exact (ModuleCat.isZero_of_subsingleton (simplicialPairCohomology R M P₁ q)).eq_of_src _ _

/-- Actual simplicial-pair restrictions determine a class under the overlap vanishing. -/
theorem relativeMayerVietorisCohomology_ext
    (sqL : IsPushout t.left l.left r.left b.left) [Mono t.left]
    (sqR : IsPushout t.right l.right r.right b.right) [Mono t.right] (n : ℕ)
    (hvan : ∀ q, q + 1 = n → Subsingleton (simplicialPairCohomology R M P₁ q))
    (a c : simplicialPairCohomology R M P₄ n)
    (h₂ : simplicialPairCohomologyMap R M r n a = simplicialPairCohomologyMap R M r n c)
    (h₃ : simplicialPairCohomologyMap R M b n a = simplicialPairCohomologyMap R M b n c) :
    a = c := by
  have := mono_relativeMayerVietorisCohomology_restrictions R M sqL sqR n hvan
  apply (ModuleCat.mono_iff_injective
    (biprod.lift (simplicialPairCohomologyMap R M r n)
      (simplicialPairCohomologyMap R M b n))).mp inferInstance
  simp only [biprod.lift_eq, ModuleCat.hom_add, LinearMap.add_apply,
    ConcreteCategory.comp_apply, h₂, h₃]

/-- Restrictions to two subcomplexes determine a class on the union under overlap vanishing. -/
theorem relativeCohomologyRestriction_ext (P : SSetPair.{w})
    {A₁ A₂ A₃ A₄ : P.right.Subcomplex} (sq : SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄)
    (n : ℕ) (hvan : ∀ q, q + 1 = n →
      Subsingleton (simplicialPairCohomology R M (P.restrict A₁) q))
    (a c : simplicialPairCohomology R M (P.restrict A₄) n)
    (h₂ : simplicialPairCohomologyMap R M (simplicialPairRestrictionMap P sq.le₂₄) n a =
      simplicialPairCohomologyMap R M (simplicialPairRestrictionMap P sq.le₂₄) n c)
    (h₃ : simplicialPairCohomologyMap R M (simplicialPairRestrictionMap P sq.le₃₄) n a =
      simplicialPairCohomologyMap R M (simplicialPairRestrictionMap P sq.le₃₄) n c) :
    a = c :=
  relativeMayerVietorisCohomology_ext R M
    (simplicialPairRestriction_isPushout_left P sq)
    (simplicialPairRestriction_isPushout_right P sq) n hvan a c h₂ h₃

/-- Original restrictions over an open cover detect classes if the preceding overlap vanishes. -/
theorem relativeCohomology_ext_openCover {X : TopCat.{w}} (A U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ)
    (hvan : ∀ q, q + 1 = n → Subsingleton
      ((TopPair.interPair (U ∩ V) A).singularCohomology R k M q))
    (a c : (TopPair.ofSubset A).singularCohomology R k M n)
    (haU : TopPair.singularCohomologyMap (TopPair.excisionMap U A) n a =
      TopPair.singularCohomologyMap (TopPair.excisionMap U A) n c)
    (haV : TopPair.singularCohomologyMap (TopPair.excisionMap V A) n a =
      TopPair.singularCohomologyMap (TopPair.excisionMap V A) n c) : a = c := by
  let P := TopPair.toSSetPair.obj (TopPair.ofSubset A)
  let sq := singularInterPairSubcomplex_bicart A U V
  let ρ := simplicialPairCohomologyMap R M
    (P.restrictι ((TopPair.ofSubset A).smallSingularSubcomplex ![U, V])) n
  have : IsIso ρ := isIso_relativeSmallCohomologyMap R M (TopPair.ofSubset A) ![U, V]
    (TauCeti.isOpen_vecCons hU hV) (by
      change (⋃ i : Fin 2, (![U, V] i : Set X)) = Set.univ
      rw [TauCeti.iUnion_vecCons]
      exact hcover) n
  apply (asIso ρ).toLinearEquiv.injective
  apply relativeCohomologyRestriction_ext R M P sq n
  · intro q hq
    have := hvan q hq
    exact (singularInterPairCohomologyEquiv A (U ∩ V) R M q).injective.subsingleton
  · apply (singularInterPairCohomologyEquiv A U R M n).injective
    exact (singularInterPairCohomologyEquiv_restrictι A U R M n _ sq.le₂₄ a).trans
      (haU.trans (singularInterPairCohomologyEquiv_restrictι A U R M n _ sq.le₂₄ c).symm)
  · apply (singularInterPairCohomologyEquiv A V R M n).injective
    exact (singularInterPairCohomologyEquiv_restrictι A V R M n _ sq.le₃₄ a).trans
      (haV.trans (singularInterPairCohomologyEquiv_restrictι A V R M n _ sq.le₃₄ c).symm)

end Smoothability

namespace Smoothability
variable {k : Type w} [CommRing k] (R M : ModuleCat.{w} k) [Module.Projective k R]
  {X : TopCat.{w}} (A U V : Set X)

/-- Original restrictions over two open subsets jointly detect union classes when the
preceding relative cohomology of the actual overlap vanishes. -/
theorem relativeCohomology_ext_union (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (hvan : ∀ q, q + 1 = n → Subsingleton
      ((TopPair.interPair (U ∩ V) A).singularCohomology R k M q))
    (a c : (TopPair.interPair (U ∪ V) A).singularCohomology R k M n)
    (haU : TopPair.singularCohomologyMap (interPairInclusion A Set.subset_union_left) n a =
      TopPair.singularCohomologyMap (interPairInclusion A Set.subset_union_left) n c)
    (haV : TopPair.singularCohomologyMap (interPairInclusion A Set.subset_union_right) n a =
      TopPair.singularCohomologyMap (interPairInclusion A Set.subset_union_right) n c) : a = c := by
  let Y := TopCat.of ↥(U ∪ V)
  let A' : Set Y := Subtype.val ⁻¹' A
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  have hc : U' ∪ V' = Set.univ := by
    ext p
    exact iff_true_intro p.property
  apply relativeCohomology_ext_openCover R M A' U' V'
    (hU.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val) hc n
  · intro q hq
    have hz := hvan q hq
    let e := ((TopPair.singularCohomologyFunctor R k M q).mapIso
      (interPairNestedIso A (Set.inter_subset_left.trans Set.subset_union_left :
        U ∩ V ⊆ U ∪ V)).op).toLinearEquiv
    exact ⟨fun x y => e.symm.injective
      (@Subsingleton.elim _ hz (e.symm x) (e.symm y))⟩
  · have h := congrArg (TopPair.singularCohomologyMap
        (interPairNestedIso A (Set.subset_union_left : U ⊆ U ∪ V)).hom n) haU
    simp only [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
      interPairNestedIso_hom_comp_inclusion] at h
    exact h
  · have h := congrArg (TopPair.singularCohomologyMap
        (interPairNestedIso A (Set.subset_union_right : V ⊆ U ∪ V)).hom n) haV
    simp only [← ConcreteCategory.comp_apply, ← TopPair.singularCohomologyMap_comp,
      interPairNestedIso_hom_comp_inclusion] at h
    exact h

end Smoothability
