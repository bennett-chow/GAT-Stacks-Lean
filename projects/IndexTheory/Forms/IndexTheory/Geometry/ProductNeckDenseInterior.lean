import IndexTheory.Geometry.ProductNeckDomain
import DifferentialGeometry.Topology.Manifold.InteriorImage

/-! # Density of the interior of a product-neck domain -/
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {M Y : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- A closed domain with the prescribed negative side of a product neck is the closure of
its interior. In particular, its boundary contributes no undetectable continuous section. -/
theorem closure_interior_productNeckDomain
    (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
    {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
    {K : Set M} (hK : IsClosed K)
    (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
    (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε)) : closure (interior K) = K := by
  obtain ⟨C, hzero⟩ := exists_smoothBoundaryAtlas_productNeckDomain c hε hsrc hK hside hfr
  let _ := C.toChartedSpace
  let _ := C.isManifold
  have hz : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K := by
    intro x
    rw [frontier_productNeckDomain c hε hsrc hK hside hfr]
    exact hzero x
  have hd := DifferentialGeometry.Topology.Manifold.closure_image_interior_eq_closure_range
    (𝓡∂ 4) (M := K)
  rw [C.image_interior_subtype_val hz, hK.closure_eq] at hd
  exact hd
end IndexTheory
