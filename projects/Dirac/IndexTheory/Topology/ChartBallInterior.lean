import IndexTheory.Topology.OpenPartialHomeomorphInterior
import IndexTheory.Topology.BallDomainAtlas

/-! # The interior of an actual closed coordinate ball -/
open Set Metric Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.BallChart
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]

/-- The interior of a closed chart ball is the actual open chart ball. -/
theorem interior_closedBall_image (c : BallChart (n+1) (𝓡 (n+1)) M) :
    _root_.interior (c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) =
      c.chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1 := by
  have h := c.chart.toOpenPartialHomeomorph.image_interior_of_subset_source
    ((closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)).trans c.closedBall_subset_source)
  change c.chart '' _root_.interior (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) =
    _root_.interior (c.chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) at h
  rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) one_ne_zero] at h
  exact h.symm

end DifferentialGeometry.Topology.BallChart
