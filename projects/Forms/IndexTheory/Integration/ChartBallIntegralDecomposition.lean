import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Collar
import IndexTheory.Topology.ChartBallInterior
import IndexTheory.Integration.PuncturedDomainIntegral

/-! # Bulk integration after deleting actual coordinate balls -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry
namespace IndexTheory
variable {n : ℕ} {A M : Type*} [Fintype A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] [SigmaCompactSpace M] {K : Set M}

/-- Subtract the actual open chart balls and add back their closed-ball
integrals. Their smooth atlases and null boundaries are derived from the
charts, so no integral identity or boundary-null hypothesis is required. -/
theorem integralTopFormOn_punctured_chartBalls
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (α : DifferentialForm (𝓡 (n+1)) M (n+1)) (hK : IsCompact K)
    (c : A → Topology.BallChart (n+1) (𝓡 (n+1)) M)
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1 ⊆ K)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    integralTopFormOn g o α K =
      integralTopFormOn g o α
        (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1) +
      ∑ a, integralTopFormOn g o α
        ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := by
  have h := integralTopFormOn_punctured_domains g o α hK Finset.univ
    (fun a => (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1)
    (fun a => (c a).closedBallAtlas)
    (fun a _ => (c a).isCompact_closedBall_image)
    (fun a _ => hinside a) (fun a _ b _ hab => hdisj hab)
  simpa only [Topology.BallChart.interior_closedBall_image,Finset.mem_univ,iUnion_true] using h

end IndexTheory
