/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntersectionNaturality
public import DifferentialGeometry.Topology.Homology.CapSupport
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallCycles
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCochains

/-! # Actual cap classes supported on one side of an open cover -/

public section
noncomputable section

open CategoryTheory Set DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

universe u
variable {X : Type u} [TopologicalSpace X]

/-- A class whose restriction vanishes admits an actual cocycle representative
vanishing on every chain in that subspace. -/
theorem exists_cocycle_vanishing_on (n : ℕ) (A : Set X)
    (a : integralSingularCohomology n X)
    (ha : integralSingularCohomologyMap n (singularSubspaceInclusion A) a = 0) :
    ∃ φ : LinearMap.ker ((integralSingularCochains X).sc n).g.hom,
      moduleHomologyClass ((integralSingularCochains X).sc n) φ = a ∧
      integralSingularCochainPullback n (singularSubspaceInclusion A) φ.val = 0 := by
  obtain ⟨b, hb⟩ := (integralRelativeCohomology_exact_absolute n A a).mp ha
  obtain ⟨β, rfl⟩ := moduleHomologyClass_surjective ((integralRelativeCochains A).sc n) b
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.up ℕ) n).map
    (integralRelativeCochainInclusion A)
  refine ⟨moduleCycleMap P β, (moduleHomologyClass_map P β).symm.trans hb, ?_⟩
  exact congrArg (fun f : integralRelativeCochains A ⟶ integralSingularCochains A => f.f n β.val)
    (integralRelativeCochainInclusion_comp A)

/-- Positive-degree homology has representatives small for any two-set open cover. -/
theorem exists_small_homology_cycle (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (a : integralSingularHomology (n + 1) X) :
    ∃ c : LinearMap.ker ((integralSingularChains X).sc (n + 1)).g.hom,
      moduleHomologyClass ((integralSingularChains X).sc (n + 1)) c = a ∧
      c.val ∈ integralSingularSmallChains (n + 1) (twoSetCover U V) := by
  obtain ⟨d, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc (n + 1)) a
  have ho : ∀ i, IsOpen (twoSetCover U V i) := by
    intro i
    cases i
    · exact hU
    · exact hV
  have hc : ∀ x, ∃ i, x ∈ twoSetCover U V i := by
    intro x
    have hx : x ∈ U ∪ V := hcover ▸ mem_univ x
    rcases hx with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  have hd := d.property
  change (integralSingularChains X).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) d.val = 0 at hd
  rw [ChainComplex.next_nat_succ] at hd
  obtain ⟨s, hs, hz, b, hb⟩ := exists_small_cycle_representative n (twoSetCover U V) ho hc d.val hd
  let c : LinearMap.ker ((integralSingularChains X).sc (n + 1)).g.hom := ⟨s, by
    change (integralSingularChains X).d (n + 1) ((ComplexShape.down ℕ).next (n + 1)) s = 0
    rwa [ChainComplex.next_nat_succ]⟩
  refine ⟨c, ?_, hs⟩
  symm
  apply (moduleHomologyClass_eq_iff _ d c).mpr
  change ∃ b' : (integralSingularChains X).X ((ComplexShape.down ℕ).prev (n + 1)),
    (integralSingularChains X).d ((ComplexShape.down ℕ).prev (n + 1)) (n + 1) b' = d.val - c.val
  rw [ChainComplex.prev]
  exact ⟨b, hb⟩

/-- A cycle carried by a subspace is the actual inclusion image of a cycle there. -/
theorem exists_subspace_cycle_of_carrier (n : ℕ) (U : Set X)
    (c : LinearMap.ker ((integralSingularChains X).sc n).g.hom)
    (hc : c.val ∈ integralSingularChainsIn n U) :
    ∃ z : LinearMap.ker ((integralSingularChains U).sc n).g.hom,
      (integralSingularChainMap (singularSubspaceInclusion U)).f n z.val = c.val := by
  let z := integralSingularChainRestriction n U ⟨c.val, hc⟩
  have hz : (integralSingularChainMap (singularSubspaceInclusion U)).f n z = c.val :=
    integralSingularChainRestriction_inclusion n U ⟨c.val, hc⟩
  refine ⟨⟨z, ?_⟩, hz⟩
  change (integralSingularChains U).d n ((ComplexShape.down ℕ).next n) z = 0
  apply integralSingularChainInclusion_injective ((ComplexShape.down ℕ).next n) U
  have h := congrArg (fun f : (integralSingularChains U).X n ⟶
    (integralSingularChains X).X ((ComplexShape.down ℕ).next n) => f z)
    ((integralSingularChainMap (singularSubspaceInclusion U)).comm n ((ComplexShape.down ℕ).next n))
  simp only [ModuleCat.comp_apply] at h
  rw [map_zero, ← h, hz]
  exact c.property

/-- Capping a degree-two class vanishing on the second open piece yields an
actual homology class coming from the first piece. -/
theorem capTwo_mem_range_of_restriction_zero (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (a : integralSingularCohomology 2 X)
    (ha : integralSingularCohomologyMap 2 (singularSubspaceInclusion V) a = 0)
    (u : integralSingularHomology 4 X) :
    integralSingularCohomologyCapProduct 2 2 a u ∈
      LinearMap.range (integralSingularHomologyMap 2 (singularSubspaceInclusion U)) := by
  obtain ⟨φ, rfl, hφ⟩ := exists_cocycle_vanishing_on 2 V a ha
  obtain ⟨c, rfl, hc⟩ := exists_small_homology_cycle 3 U V hU hV hcover u
  rw [integralSingularCohomologyCapProduct_class]
  have hφd : integralSingularCoboundary X 2 3 φ.val = 0 := by
    have h := φ.property
    change integralSingularCoboundary X 2 ((ComplexShape.up ℕ).next 2) φ.val = 0 at h
    rwa [CochainComplex.next] at h
  let d := integralSingularCapCycleMap 2 2 φ.val hφd c
  have hd : d.val ∈ integralSingularChainsIn 2 U := by
    rw [show d.val = integralSingularCapProduct 2 2 φ.val c.val from
      integralSingularCapCycleMap_apply 2 2 φ.val hφd c]
    exact integralSingularCapProduct_mem_carrier_of_small 2 2 φ.val U V hφ hc
  obtain ⟨z, hz⟩ := exists_subspace_cycle_of_carrier 2 U d hd
  refine ⟨moduleHomologyClass ((integralSingularChains U).sc 2) z, ?_⟩
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 2).map
    (integralSingularChainMap (singularSubspaceInclusion U))
  change ShortComplex.homologyMap P (moduleHomologyClass _ z) = _
  rw [moduleHomologyClass_map]
  congr 1
  exact Subtype.ext hz

/-- Opposite-side classes have zero actual intersection evaluation. This uses
small singular chains and relative cocycles, without a fundamental-class hypothesis. -/
theorem intersectionForm_eq_zero_of_cover_restrictions (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (a b : IntegralH2 X)
    (ha : integralSingularCohomologyMap 2 (singularSubspaceInclusion V) a = 0)
    (hb : integralSingularCohomologyMap 2 (singularSubspaceInclusion U) b = 0)
    (u : integralSingularHomology 4 X) : intersectionForm u a b = 0 := by
  obtain ⟨c, hc⟩ := capTwo_mem_range_of_restriction_zero U V hU hV hcover a ha u
  change capEvaluation 2 b (integralSingularCohomologyCapProduct 2 2 a u) = 0
  rw [← hc, ← capEvaluation_natural, hb]
  simp [capEvaluation]

/-- Vanishing of pullback by an open embedding is equivalent to vanishing on its
actual range; this direction is useful for geometric open covers. -/
theorem cohomologyRestriction_range_eq_zero_of_map_eq_zero
    {Y : Type u} [TopologicalSpace Y] (n : ℕ) (f : C(Y, X))
    (hf : Topology.IsOpenEmbedding f) (a : integralSingularCohomology n X)
    (ha : integralSingularCohomologyMap n f a = 0) :
    integralSingularCohomologyMap n (singularSubspaceInclusion (range f)) a = 0 := by
  let e := hf.isEmbedding.toHomeomorph
  apply (integralCohomologyHomeomorphEquiv n e).injective
  rw [map_zero, integralCohomologyHomeomorphEquiv_apply]
  have he : (singularSubspaceInclusion (range f)).comp ⟨e, e.continuous⟩ = f := by
    ext x
    rfl
  have h := LinearMap.congr_fun
    (integralSingularCohomologyMap_comp n (⟨e, e.continuous⟩ : C(Y, range f))
      (singularSubspaceInclusion (range f))) a
  rw [he] at h
  exact h.symm.trans ha

/-- An open cover specified by embeddings has the same opposite-side vanishing
property for the actual intersection evaluation. -/
theorem intersectionForm_eq_zero_of_embedding_cover
    {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, X)) (hf : Topology.IsOpenEmbedding f)
    (g : C(Z, X)) (hg : Topology.IsOpenEmbedding g) (hcover : range f ∪ range g = univ)
    (a b : IntegralH2 X)
    (ha : integralSingularCohomologyMap 2 g a = 0)
    (hb : integralSingularCohomologyMap 2 f b = 0)
    (u : integralSingularHomology 4 X) : intersectionForm u a b = 0 :=
  intersectionForm_eq_zero_of_cover_restrictions (range f) (range g)
    hf.isOpen_range hg.isOpen_range hcover a b
    (cohomologyRestriction_range_eq_zero_of_map_eq_zero 2 g hg a ha)
    (cohomologyRestriction_range_eq_zero_of_map_eq_zero 2 f hf b hb) u

end Smoothability
