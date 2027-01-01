import SpinCIndex.CanonicalDeterminant.IndexTheory.Donaldson.IntersectionPerfect
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Integral finite generation from finite cap support

An actual singular representative of the fundamental class has finite support.
Capping any cochain with it produces a chain in the span of finitely many back
faces. The cycles in that span form a finitely generated integral module because
ℤ is Noetherian. Actual cap surjectivity then makes actual H₂ its quotient.
No field-coefficient or Hodge-finiteness argument is used.
-/
noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
namespace IndexTheory.Donaldson
open DifferentialGeometry.Topology
universe u
variable {X : Type u} [TopologicalSpace X]

local instance (priority := 2000) supportSubmoduleIntModule {A : Type*} [AddCommGroup A]
    [Module ℤ A] (P : _root_.Submodule ℤ A) : Module ℤ P := P.module

/-- The actual back two-face in the Alexander–Whitney cap formula. -/
def backTwoChain (σ : integralSingularSimplex 4 X) : (integralSingularChains X).X 2 :=
  integralSimplexChain 2 ((TopCat.toSSet.obj (TopCat.of X)).map
    (SimplexCategory.subinterval 2 2 (by decide : 2 + 2 ≤ 4)).op σ)

/-- The finite span determined by the support of one actual four-chain. -/
def capSupportSpan (c : (integralSingularChains X).X 4) :
    _root_.Submodule ℤ ((integralSingularChains X).X 2) :=
  _root_.Submodule.span ℤ (backTwoChain ''
    (↑(integralSingularChainRepr 4 X c).support : Set (integralSingularSimplex 4 X)))

/-- The support span is integrally finitely generated. -/
theorem capSupportSpan_finite (c : (integralSingularChains X).X 4) :
    Module.Finite ℤ (capSupportSpan c) := by
  exact Module.Finite.span_of_finite ℤ
    ((integralSingularChainRepr 4 X c).support.finite_toSet.image (backTwoChain (X := X)))

/-- Every cap with the fixed four-chain lies in its SAME finite support span. -/
theorem capTwo_mem_supportSpan (c : (integralSingularChains X).X 4)
    (φ : integralSingularCochain 2 X) :
    integralSingularCapProduct 2 2 φ c ∈ capSupportSpan c := by
  classical
  have hc := (integralSingularChainBasis 4 X).linearCombination_repr c
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
  have hcap := congrArg (integralSingularCapProduct 2 2 φ) hc
  erw [map_sum] at hcap
  rw [← hcap]
  apply _root_.Submodule.sum_mem
  intro σ hσ
  have hm := (integralSingularCapProduct 2 2 φ).map_smul
    ((integralSingularChainBasis 4 X).repr c σ) (integralSingularChainBasis 4 X σ)
  erw [hm, integralSingularChainBasis_apply]
  apply (capSupportSpan c).smul_mem
  erw [integralSingularCapProduct_simplex 2 2 φ σ]
  apply (capSupportSpan c).toAddSubgroup.zsmul_mem
  apply _root_.Submodule.subset_span
  exact ⟨σ, hσ, rfl⟩

/-- Actual cap surjectivity forces integral H₂ to be finitely generated,
because a representing four-cycle has finite singular support. -/
theorem integralHomologyTwo_finite_of_cap_surjective
    (u : integralSingularHomology 4 X)
    (hcap : Function.Surjective (fun a : IntegralH2 X =>
      integralSingularCohomologyCapProduct 2 2 a u)) :
    Module.Finite ℤ (integralSingularHomology 2 X) := by
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc 4) u
  let K := LinearMap.ker ((integralSingularChains X).sc 2).g.hom
  let N := capSupportSpan c.val
  let Z := N.comap K.subtype
  let i : Z →ₗ[ℤ] N := (K.subtype.comp Z.subtype).codRestrict N (fun z => z.property)
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    change (i x).val = (i y).val
    exact congrArg Subtype.val h
  let : Module.Finite ℤ N := capSupportSpan_finite c.val
  let : Module.Finite ℤ Z := Module.Finite.of_injective i hi
  let f : Z →ₗ[ℤ] integralSingularHomology 2 X :=
    (moduleHomologyClass ((integralSingularChains X).sc 2)).comp Z.subtype
  apply Module.Finite.of_surjective f
  intro y
  obtain ⟨a, ha⟩ := hcap y
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc 2) a
  have hφ : integralSingularCoboundary X 2 3 φ.val = 0 := by
    have h := φ.property
    change integralSingularCoboundary X 2 ((ComplexShape.up ℕ).next 2) φ.val = 0 at h
    rwa [CochainComplex.next] at h
  let z : K := integralSingularCapCycleMap 2 2 φ.val hφ c
  have hz : z ∈ Z := capTwo_mem_supportSpan c.val φ.val
  refine ⟨⟨z, hz⟩, ?_⟩
  change moduleHomologyClass ((integralSingularChains X).sc 2) z = y
  exact (integralSingularCohomologyCapProduct_class 2 2 φ c).symm.trans ha

end IndexTheory.Donaldson

namespace IndexTheory.Donaldson
open DifferentialGeometry.Topology
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M]

/-- The supplied actual fundamental class produces finite integral H₂. -/
theorem integralHomologyTwo_finite (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) : Module.Finite ℤ (integralSingularHomology 2 M) :=
  integralHomologyTwo_finite_of_cap_surjective u (cap_two_bijective u hu).surjective

/-- Actual integral H² is finitely generated by actual cap duality. -/
theorem integralH2_finite (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) : Module.Finite ℤ (IntegralH2 M) := by
  let := integralHomologyTwo_finite u hu
  exact Module.Finite.of_surjective (capTwoEquiv u hu).symm.toLinearMap
    (capTwoEquiv u hu).symm.surjective

/-- With simple connectivity, finite integral H² is a genuinely free lattice. -/
theorem integralH2_free [SimplyConnectedSpace M] (u : integralSingularHomology 4 M)
    (hu : IsFundamentalClass4 u) : Module.Free ℤ (IntegralH2 M) := by
  let := integralH2_finite u hu
  exact integralH2_free_of_finite

end IndexTheory.Donaldson
