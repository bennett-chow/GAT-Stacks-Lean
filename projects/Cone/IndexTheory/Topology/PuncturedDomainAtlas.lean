import IndexTheory.Topology.DomainIntersections
import DifferentialGeometry.Topology.Manifold.PuncturedBoundaryAtlas

/-! # Removing finitely many interior coordinate balls from a smooth domain -/

open Set Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M]
  {K : Set M} {A : Type*} [Finite A]

/-- Deleting finitely many disjoint coordinate balls contained strictly inside a
smooth domain yields an atlas on the literal punctured subset. The size-two
separation is the standard buffered ball-chart hypothesis. -/
def punctureBalls (C : SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1) K)
    (c : A → BallChart (n + 1) (𝓡 (n + 1)) M)
    (hdisjoint : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      ⊆ interior K) :
    SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1)
      (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  classical
  let U := ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let F := ⋃ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hFclosed : IsClosed F := isClosed_iUnion_of_finite
    (fun a => (c a).isCompact_closedBall_image.isClosed)
  have hUF : U ⊆ F := iUnion_mono fun a => image_mono ball_subset_closedBall
  have hFK : F ⊆ interior K := iUnion_subset hinside
  have hfront : Disjoint (frontier K) (frontier Uᶜ) := by
    rw [frontier_compl]
    apply disjoint_left.mpr
    intro x hxK hxU
    exact hxK.2
      (hFK (closure_minimal hUF hFclosed (frontier_subset_closure hxU)))
  let D := Classical.choose (BallChart.exists_smoothBoundaryAtlas_ball_complement c hdisjoint)
  exact C.inter D hfront

omit [IsManifold (𝓡 (n + 1)) ∞ M] [T2Space M] [Finite A] in
/-- Compactness is preserved by the same finite puncturing construction. -/
theorem isCompact_punctureBalls (hK : IsCompact K)
    (c : A → BallChart (n + 1) (𝓡 (n + 1)) M) :
    IsCompact (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  apply hK.diff
  exact isOpen_iUnion fun a => (c a).isOpen_chart_image_ball

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
