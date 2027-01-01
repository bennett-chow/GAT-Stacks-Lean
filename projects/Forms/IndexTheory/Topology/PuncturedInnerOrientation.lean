import IndexTheory.Topology.PuncturedInnerBoundary
import IndexTheory.Topology.ChartSphereOrientation

/-! # The orientation of the actual inner boundaries of a punctured domain -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {A M : Type*} [Finite A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- The actual chart parametrization of an inner boundary preserves the
opposite unit-sphere orientation when the ambient chart is positive. -/
theorem puncturedInnerBoundaryDiffeomorph_preservesOppositeOrientation
    (hn : 1 ≤ n) (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K)
    (hK : IsClosed K) (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (c : A → BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
      ⊆ interior K) (a : A)
    (hpos : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
      Orientation.map (Fin (n+1))
        (((c a).chart.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞
          ((c a).sphere_subset_source z.property)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation = o.orientation ((c a).chart z.val)) :
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    (C.puncturedInnerBoundaryDiffeomorph hK c hdisj hinside a).preservesOrientation
      (sphereOrientation n hn).opposite
      ((IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)).restrictOpen
        (C.puncturedBoundaryPiece hK c hdisj hinside (some a))) := by
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  exact D.chartSphereDiffeomorph_preservesOppositeOrientation hn g o (c a)
    (fun _ hx ha => hx.2 (mem_iUnion.mpr ⟨a,ha⟩)) hpos
    (C.puncturedBoundaryPiece hK c hdisj hinside (some a))
    (C.puncturedInnerBoundaryDiffeomorph hK c hdisj hinside a)
    (C.puncturedInnerBoundaryDiffeomorph_apply_val hK c hdisj hinside a)

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
