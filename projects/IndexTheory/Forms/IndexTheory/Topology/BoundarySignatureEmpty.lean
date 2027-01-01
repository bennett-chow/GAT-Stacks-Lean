import IndexTheory.Topology.BoundaryFundamentalClass

/-! # Vanishing of the boundary signature on an empty manifold -/
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M] [IsEmpty M]

/-- The boundary signature of the empty oriented four-manifold is zero. -/
theorem boundarySignature_eq_zero_of_isEmpty
    (o : ManifoldOrientation (𝓡∂ 4) M 4) : boundarySignature o = 0 := by
  have ho : o.opposite = o := ManifoldOrientation.ext (fun x => isEmptyElim x)
  have hs := boundarySignature_opposite o
  rw [ho] at hs
  omega

end IndexTheory.DeRham
