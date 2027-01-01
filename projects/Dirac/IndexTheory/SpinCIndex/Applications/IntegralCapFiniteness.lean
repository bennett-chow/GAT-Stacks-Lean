import IndexTheory.Donaldson.IntersectionForm
import DifferentialGeometry.Topology.Homology.ManifoldCapDuality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Integral homology finiteness from the actual cap map

This independent supporting module generalizes the Pro's degree-(2,2)
finite-support proof in `IndexTheory.Donaldson.IntegralFiniteGeneration`
(commit 411bae2ac234c035ad1c89ef1b34320a579da95c). The owner file is unchanged.
The new degree-(3,1) consequence supplies integral H1 finiteness for the
original supplied fundamental class, without simple connectivity or freeness.

A fixed singular cycle has finite support. Every cap lies in the integer
span of its finitely many back faces. Noetherianity of Z makes the cycles
in this span finite, and cap surjectivity makes actual homology its quotient.
The compact-manifold theorem uses the pinned genuine geometric cap duality.
These results do not construct the natural real cohomology comparison, a
first Chern class, or an integration calibration for the supplied orientation.
-/

noncomputable section
open CategoryTheory AlgebraicTopology
open scoped Simplicial
namespace IndexTheory.SpinCIndex.IntegralCapFiniteness
open DifferentialGeometry.Topology
universe u
variable {X : Type u} [TopologicalSpace X]

private local instance supportSubmoduleIntModule {A : Type*} [AddCommGroup A]
    [Module ℤ A] (P : _root_.Submodule ℤ A) : Module ℤ P := P.module

private def backChain (k m : ℕ) (σ : integralSingularSimplex (k + m) X) :
    (integralSingularChains X).X m :=
  integralSimplexChain m ((TopCat.toSSet.obj (TopCat.of X)).map
    (SimplexCategory.subinterval k m le_rfl).op σ)

private def supportSpan (k m : ℕ) (c : (integralSingularChains X).X (k + m)) :
    _root_.Submodule ℤ ((integralSingularChains X).X m) :=
  _root_.Submodule.span ℤ (backChain k m ''
    (↑(integralSingularChainRepr (k + m) X c).support :
      Set (integralSingularSimplex (k + m) X)))

private theorem supportSpan_finite (k m : ℕ) (c : (integralSingularChains X).X (k + m)) :
    Module.Finite ℤ (supportSpan k m c) := by
  exact Module.Finite.span_of_finite ℤ
    ((integralSingularChainRepr (k + m) X c).support.finite_toSet.image (backChain k m))

private theorem cap_mem_supportSpan (k m : ℕ) (c : (integralSingularChains X).X (k + m))
    (φ : integralSingularCochain k X) :
    integralSingularCapProduct k m φ c ∈ supportSpan k m c := by
  classical
  have hc := (integralSingularChainBasis (k + m) X).linearCombination_repr c
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
  have hcap := congrArg (integralSingularCapProduct k m φ) hc
  erw [map_sum] at hcap
  rw [← hcap]
  apply _root_.Submodule.sum_mem
  intro σ hσ
  have hm := (integralSingularCapProduct k m φ).map_smul
    ((integralSingularChainBasis (k + m) X).repr c σ)
    (integralSingularChainBasis (k + m) X σ)
  erw [hm, integralSingularChainBasis_apply]
  apply (supportSpan k m c).smul_mem
  erw [integralSingularCapProduct_simplex k m φ σ]
  apply (supportSpan k m c).toAddSubgroup.zsmul_mem
  apply _root_.Submodule.subset_span
  exact ⟨σ, hσ, rfl⟩

/-- Surjectivity of the actual cap with one integral class makes its target
homology finitely generated over Z, by finite singular support. -/
theorem integralHomology_finite_of_cap_surjective (k m : ℕ)
    (u : integralSingularHomology (k + m) X)
    (hcap : Function.Surjective (fun a : integralSingularCohomology k X =>
      integralSingularCohomologyCapProduct k m a u)) :
    Module.Finite ℤ (integralSingularHomology m X) := by
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc (k + m)) u
  let K := LinearMap.ker ((integralSingularChains X).sc m).g.hom
  let N := supportSpan k m c.val
  let Z := N.comap K.subtype
  let i : Z →ₗ[ℤ] N := (K.subtype.comp Z.subtype).codRestrict N (fun z => z.property)
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    change (i x).val = (i y).val
    exact congrArg Subtype.val h
  let : Module.Finite ℤ N := supportSpan_finite k m c.val
  let : Module.Finite ℤ Z := Module.Finite.of_injective i hi
  let f : Z →ₗ[ℤ] integralSingularHomology m X :=
    (moduleHomologyClass ((integralSingularChains X).sc m)).comp Z.subtype
  apply Module.Finite.of_surjective f
  intro y
  obtain ⟨a, ha⟩ := hcap y
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains X).sc k) a
  have hφ : integralSingularCoboundary X k (k + 1) φ.val = 0 := by
    have h := φ.property
    change integralSingularCoboundary X k ((ComplexShape.up ℕ).next k) φ.val = 0 at h
    rwa [CochainComplex.next] at h
  let z : K := integralSingularCapCycleMap k m φ.val hφ c
  have hz : z ∈ Z := cap_mem_supportSpan k m c.val φ.val
  refine ⟨⟨z, hz⟩, ?_⟩
  change moduleHomologyClass ((integralSingularChains X).sc m) z = y
  exact (integralSingularCohomologyCapProduct_class k m φ c).symm.trans ha

/-- An actual supplied local-generator fundamental class on a compact
boundaryless topological manifold gives finite integral homology in degree m.
The dimension and universe scope are those of the pinned cap-duality producer. -/
theorem integralHomology_finite_of_local_generators
    {E M : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
    (k m : ℕ) (hkm : k + m = Module.finrank ℝ E)
    (u : integralSingularHomology (k + m) M)
    (hu : ∀ p : M, Function.Bijective (fun z : ℤ =>
      z • integralAbsoluteToRelative (k + m) ({p}ᶜ : Set M) u)) :
    Module.Finite ℤ (integralSingularHomology m M) :=
  integralHomology_finite_of_cap_surjective k m u
    (integralSingularCohomologyCapProduct_bijective_of_chartedSpace_of_local_generators
      k m hkm u hu).surjective

/-- The original integral H1 is finite over Z on a compact four-manifold
with the supplied original fundamental class. Torsion is retained; there is
no simple-connectivity or smoothness hypothesis and no sign calibration claim. -/
theorem integralHomologyOne_finite4
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (u : integralSingularHomology 4 M) (hu : Donaldson.IsFundamentalClass4 u) :
    Module.Finite ℤ (integralSingularHomology 1 M) :=
  integralHomology_finite_of_local_generators (E := EuclideanSpace ℝ (Fin 4))
    3 1 (by simp) u hu

end IndexTheory.SpinCIndex.IntegralCapFiniteness
