/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeProductFiber
public import TauCeti.Topology.VectorBundle.ThomClass
public import Mathlib.Algebra.Field.ZMod

/-! # Uniqueness of the original Thom class of a trivial real bundle modulo two

The product-to-bundle map is an isomorphism of the original topological pairs and retains
all original fibre inclusions. Fibre restrictions therefore determine a rank-degree Thom
cohomology class over any field, and cohomology vanishes below the real rank. Modulo two,
each fibre has a unique generating class. Combining this with TauCeti's existing construction
proves existence and uniqueness of the original trivial-bundle Thom class.

This is the trivial-bundle case in Milnor--Stasheff, *Characteristic Classes*, Section 10,
Theorem 10.2 (pp. 106--109). No connectedness, compactness or nonemptiness is required of the base.
-/

public section

open Bundle CategoryTheory Limits Topology TauCeti
open scoped TensorProduct
noncomputable section
namespace Smoothability
section Pair
variable (B : Type) [TopologicalSpace B]
variable (F : Type) [TopologicalSpace F] [Zero F]

/-- The original product pair identifies with the original trivial-bundle Thom pair. -/
@[expose] def trivialThomPairProductMap :
    topPairProdLeft (TopCat.of B) (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))) ⟶
      thomPair F (Bundle.Trivial B F) :=
  TopPair.ofHom (TopCat.isoOfHomeo (Bundle.Trivial.homeomorphProd B F).symm).hom
    (TopCat.ofHom
      ⟨fun p => ⟨(Bundle.Trivial.homeomorphProd B F).symm (p.1, p.2.val),
          mem_zeroSectionCompl.mpr p.2.property⟩,
        by fun_prop⟩) (by
      apply TopCat.ext
      rintro ⟨b, v⟩
      rfl)

/-- This is an isomorphism of actual topological pairs. -/
theorem isIso_trivialThomPairProductMap : IsIso (trivialThomPairProductMap B F) := by
  have : IsIso (TopPair.Hom.fst (trivialThomPairProductMap B F)) :=
    (TopCat.isoOfHomeo (X := TopCat.of (B × F))
      (Y := TopCat.of (TotalSpace F (Bundle.Trivial B F)))
      (Bundle.Trivial.homeomorphProd B F).symm).isIso_hom
  apply TopPair.isIso_of_isIso_fst_of_surjective_snd
  intro v
  exact ⟨(v.val.proj, ⟨v.val.2, mem_zeroSectionCompl.mp v.property⟩), rfl⟩

/-- The product-to-Thom map retains the original fibre inclusions. -/
theorem topPairProdLeftPointMap_comp_trivialThomPairProductMap (b : B) :
    topPairProdLeftPointMap (TopCat.of B) (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of F))) b ≫
        trivialThomPairProductMap B F = fiberThomPairMap F (Bundle.Trivial B F) b := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro v
  exact (fiberThomPairMap_fst_apply F (Bundle.Trivial B F) b v).symm

end Pair

variable (B : Type) [TopologicalSpace B]
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Restrictions to the original fibres determine a rank-degree class of a trivial bundle. -/
theorem trivialThomCohomology_ext (K : Type) [Field K] [FiniteDimensional ℝ F]
    (a b : (thomPair F (Bundle.Trivial B F)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (Module.finrank ℝ F))
    (hab : ∀ x : B, TopPair.singularCohomologyMap (fiberThomPairMap F (Bundle.Trivial B F) x)
      (Module.finrank ℝ F) a =
      TopPair.singularCohomologyMap (fiberThomPairMap F (Bundle.Trivial B F) x)
        (Module.finrank ℝ F) b) : a = b := by
  have := isIso_trivialThomPairProductMap B F
  let e := ((TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K)
    (Module.finrank ℝ F)).mapIso (asIso (trivialThomPairProductMap B F)).op).toLinearEquiv
  apply e.injective
  change TopPair.singularCohomologyMap (trivialThomPairProductMap B F) (Module.finrank ℝ F) a =
    TopPair.singularCohomologyMap (trivialThomPairProductMap B F) (Module.finrank ℝ F) b
  apply relativeModuleCohomology_prod_fiber_ext
  · intro q hq
    exact ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularHomology_complSingleton_of_ne (ModuleCat.of K K)
        (OpenPartialHomeomorph.refl F) (x := 0) (by trivial) rfl (by omega))
  · intro x
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← TopPair.singularCohomologyMap_comp, topPairProdLeftPointMap_comp_trivialThomPairProductMap]
    exact hab x

/-- The original trivial-bundle Thom cohomology vanishes below the real fibre rank. -/
theorem subsingleton_thomPair_trivial_cohomology (K : Type) [Field K] [FiniteDimensional ℝ F]
    (q : ℕ) (hq : q < Module.finrank ℝ F) :
    Subsingleton ((thomPair F (Bundle.Trivial B F)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) q) := by
  have := isIso_trivialThomPairProductMap B F
  have hsub := subsingleton_trivialThomPair_cohomology (TopCat.of B) F K q hq
  let e := ((TopPair.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) q).mapIso
    (asIso (trivialThomPairProductMap B F)).op).toLinearEquiv
  exact ⟨fun a b => e.injective (@Subsingleton.elim _ hsub (e a) (e b))⟩

/-- A module over the two-element field has at most one element spanning the whole module. -/
theorem eq_of_span_singleton_eq_top_modTwo {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    {a b : V} (ha : Submodule.span (ZMod 2) {a} = ⊤)
    (hb : Submodule.span (ZMod 2) {b} = ⊤) : a = b := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
    (show b ∈ Submodule.span (ZMod 2) {a} by rw [ha]; trivial)
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp
    (show a ∈ Submodule.span (ZMod 2) {b} by rw [hb]; trivial)
  have hr01 : r = 0 ∨ r = 1 := by
    have hv : r.val < 2 := ZMod.val_lt r
    have hv01 : r.val = 0 ∨ r.val = 1 := by omega
    rcases hv01 with h0 | h1
    · left
      exact ZMod.val_injective 2 (by simpa using h0)
    · right
      exact ZMod.val_injective 2 (by simpa only [ZMod.val_one_eq_one_mod] using h1)
  rcases hr01 with rfl | rfl
  · simp only [zero_smul] at hr
    rw [← hr, smul_zero] at hs
    exact hs.symm.trans hr
  · simpa only [one_smul] using hr

/-- The original trivial bundle has a unique mod-two Thom class, including empty bases. -/
theorem existsUnique_isThomClass_trivial_modTwo [FiniteDimensional ℝ F] :
    ∃! u : (thomPair F (Bundle.Trivial B F)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
        (Module.finrank ℝ F), IsThomClass F (Bundle.Trivial B F) u := by
  obtain ⟨u, hu⟩ := TauCeti.exists_isThomClass_trivial B F (ZMod 2)
  refine ⟨u, hu, ?_⟩
  intro v hv
  apply trivialThomCohomology_ext B F (ZMod 2)
  intro x
  exact eq_of_span_singleton_eq_top_modTwo ((isThomClass_iff.mp hv).2 x)
    ((isThomClass_iff.mp hu).2 x)

end Smoothability
