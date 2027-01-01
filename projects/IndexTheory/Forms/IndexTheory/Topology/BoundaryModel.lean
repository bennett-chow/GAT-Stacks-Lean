import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace

/-! # Positive-dimensional Euclidean boundary models -/

open scoped Manifold

namespace DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.HasSmoothBoundary

/-- The boundary model of an `(n+1)`-dimensional half-space has positive
 dimension when `n` does. Expose the inherited instance through the boundary API. -/
instance boundaryModelE_nontrivial (n : ℕ) [NeZero n] :
    Nontrivial (boundaryModelE (𝓡∂ (n + 1))) := by
  change Nontrivial (EuclideanSpace ℝ (Fin ((n + 1) - 1)))
  simp only [Nat.add_sub_cancel]
  infer_instance

end DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.HasSmoothBoundary
