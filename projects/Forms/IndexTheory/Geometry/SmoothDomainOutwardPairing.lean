import IndexTheory.Geometry.SmoothDomainNormalLift
import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace

/-! # Coordinate-outward fields pair positively with the actual ambient normal -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ} {K : Set M}

/-- The standard outward coordinate sign on a domain tangent vector implies
positive ambient pairing with the pushed-forward unit normal. -/
theorem inner_inclusion_outwardNormal_pos_of_head_neg
    (C : SmoothBoundaryAtlas I (n+1) K) (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (x : BoundaryManifold (𝓡∂ (n+1)) K)
      (v : TangentSpace (𝓡∂ (n+1)) x.val),
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n+1))) v < 0 →
      0 < g.inner x.val.val
        (mfderiv (𝓡∂ (n+1)) I (Subtype.val : K → M) x.val v)
        (MetricUnitTangent.vec (C.outwardUnitNormalMap g x)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x v hv
  rw [C.vec_outwardUnitNormalMap,← C.inducedMetric_inner]
  rw [(C.inducedMetric g).symm]
  rw [outwardNormal_inner_euclideanHalfSpace_eq_neg_sqrt_mul_head]
  apply mul_pos_of_neg_of_neg
  · exact neg_neg_of_pos (Real.sqrt_pos.mpr (g_inner_outwardDir_pos (C.inducedMetric g) x))
  · exact hv

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
