/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ConnectedZeroCohomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ZeroHomologyMaps

/-! # IntegralZeroCohomologyPaths
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralZeroCohomologyPaths
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology AlgebraicTopology
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A genuine integral zero-cocycle has equal values at the endpoints of
each actual path, with no connectedness assumption on the entire space. -/
theorem cocycle_path (φ : integralSingularCochain 0 Y)
    (hφ : integralSingularCoboundary Y 0 1 φ = 0)
    {x y : Y} (p : Path x y) : φ (integralVertexChain x) = φ (integralVertexChain y) := by
  have h := LinearMap.congr_fun hφ (integralPathChain p)
  change φ ((integralSingularChains Y).d 1 0 (integralPathChain p)) = 0 at h
  rw [integralPathChain_boundary, map_sub, sub_eq_zero] at h
  exact h.symm

/-- Pointwise paths suffice for equality on original H⁰. No continuous
choice of these paths, or full homotopy of the maps, is required. -/
theorem map_eq_of_joined (f g : C(X, Y)) (hfg : ∀ x, Joined (f x) (g x)) :
    integralSingularCohomologyMap 0 f = integralSingularCohomologyMap 0 g := by
  apply LinearMap.ext
  intro α
  obtain ⟨φ, rfl⟩ := moduleHomologyClass_surjective ((integralSingularCochains Y).sc 0) α
  change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ)
    (.up ℕ) 0).map
    (integralSingularCochainMap f)) (moduleHomologyClass _ φ) =
    ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (.up ℕ)
      0).map
      (integralSingularCochainMap g)) (moduleHomologyClass _ φ)
  rw [moduleHomologyClass_map, moduleHomologyClass_map]
  congr 1
  apply Subtype.ext
  apply (integralSingularChainBasis 0 X).ext
  intro σ
  rw [integralSingularChainBasis_apply]
  change (show integralSingularCochain 0 Y from φ.val) ((integralSingularChainMap f).f 0
    (integralSimplexChain 0 σ)) =
    (show integralSingularCochain 0 Y from φ.val) ((integralSingularChainMap g).f 0
      (integralSimplexChain 0 σ))
  have hσ : integralSimplexChain 0 σ = integralVertexChain (TopCat.toSSetObj₀Equiv σ) := by
    simp only [integralVertexChain, Equiv.symm_apply_apply]
  rw [hσ, integralVertexChain_map, integralVertexChain_map]
  obtain ⟨p⟩ := hfg (TopCat.toSSetObj₀Equiv σ)
  have hφ : integralSingularCoboundary Y 0 1 φ.val = 0 := by
    have h := φ.property
    change integralSingularCoboundary Y 0 ((ComplexShape.up ℕ).next 0) φ.val = 0 at h
    rwa [CochainComplex.next] at h
  exact cocycle_path φ.val hφ p

end IndexTheory.Index.IntegralZeroCohomologyPaths
