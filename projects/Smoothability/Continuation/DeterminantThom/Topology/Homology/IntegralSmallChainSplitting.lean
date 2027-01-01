/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallHomology
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-! # IntegralSmallChainSplitting
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.IntegralSmallChainSplitting
open CategoryTheory DifferentialGeometry.Topology Set Module
universe u v
variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- The genuine small chain group is free on the actual small simplices.
This makes the private pinned excision argument reusable at its literal type. -/
theorem projective (n : ℕ) (U : ι → Set X) :
    Projective (ModuleCat.of ℤ (integralSingularSmallChains n U)) := by
  classical
  let s : Set (integralSingularSimplex n X) :=
    {σ | ∃ i, Set.range (integralSingularSimplexEquiv n X σ) ⊆ U i}
  let S := Submodule.span ℤ (Set.range (fun σ : s => integralSingularChainBasis n X σ.val))
  let : Module ℤ S := S.module
  let b : Basis s ℤ S := Basis.span ((integralSingularChainBasis n X).linearIndependent.comp
    (fun σ : s => σ.val) Subtype.val_injective)
  have hS : S = integralSingularSmallChains n U := by
    rw [integralSingularSmallChains_eq_span_basis, Set.image_eq_range]
  exact ModuleCat.projective_of_free (b.map (LinearEquiv.ofEq S _ hS))

/-- Keep exactly the small original basis simplices and discard the other
basis simplices. This is a degreewise retraction, not a chain retraction. -/
def projection (n : ℕ) (U : ι → Set X) :
    (integralSingularChains X).X n →ₗ[ℤ] integralSingularSmallChains n U := by
  classical
  exact (integralSingularChainBasis n X).constr ℤ (fun σ =>
    if hσ : ∃ i, Set.range (integralSingularSimplexEquiv n X σ) ⊆ U i then
      ⟨integralSingularChainBasis n X σ, by
        rw [integralSingularSmallChains_eq_span_basis]
        exact Submodule.subset_span ⟨σ, hσ, rfl⟩⟩
    else 0)

/-- The degreewise projection fixes the actual small-chain submodule. -/
theorem projection_inclusion (n : ℕ) (U : ι → Set X) :
    (projection n U).comp (integralSingularSmallChains n U).subtype =
      LinearMap.id := by
  classical
  have h : integralSingularSmallChains n U ≤ LinearMap.ker
      ((integralSingularSmallChains n U).subtype.comp (projection n U) - LinearMap.id) := by
    conv_lhs => rw [integralSingularSmallChains_eq_span_basis]
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change ((projection n U) (integralSingularChainBasis n X σ)).val -
      integralSingularChainBasis n X σ = 0
    change (∃ i, Set.range (integralSingularSimplexEquiv n X σ) ⊆ U i) at hσ
    simp only [projection, Basis.constr_basis, dite_eq_left hσ, sub_self]
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  have hc := h c.property
  change ((projection n U) c.val).val - c.val = 0 at hc
  exact sub_eq_zero.mp hc

/-- Any integral functional on the original small chains extends to the
full original chain group. No exactness of arbitrary Hom(-, Z) is assumed. -/
theorem extend_functional (n : ℕ) (U : ι → Set X)
    {M : Type*} [AddCommGroup M] [Module ℤ M]
    (φ : integralSingularSmallChains n U →ₗ[ℤ] M) :
    ∃ ψ : (integralSingularChains X).X n →ₗ[ℤ] M,
      ψ.comp (integralSingularSmallChains n U).subtype = φ := by
  refine ⟨φ.comp (projection n U), ?_⟩
  rw [LinearMap.comp_assoc, projection_inclusion, LinearMap.comp_id]

/-- The original open-cover inclusion is the forward map of a genuine
chain homotopy equivalence. The proof uses actual projectivity and the pinned
small-chain quasi-isomorphism, not an assumed dual exactness principle. -/
theorem homotopyEquiv (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ e : HomotopyEquiv (integralSingularSmallComplex U) (integralSingularChains X),
      e.hom = integralSingularSmallInclusion U := by
  let (n : ℕ) : Projective ((integralSingularSmallComplex U).X n) := projective n U
  exact (ChainComplex.quasiIso_iff_of_projective (integralSingularSmallInclusion U)).mp
    (integralSingularSmallInclusion_quasiIso U hU hcover)

end IndexTheory.Index.IntegralSmallChainSplitting
