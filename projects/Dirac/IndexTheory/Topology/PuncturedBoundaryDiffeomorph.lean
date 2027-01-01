import IndexTheory.Topology.PuncturedBoundaryPieces
import IndexTheory.Topology.BoundaryFrontierDiffeomorph

/-! # The outer boundary is unchanged by interior punctures -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {A M : Type*} [Finite A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}
  (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsClosed K)
  (c : A → BallChart (n+1) (𝓡 (n+1)) M)
  (hdisj : Pairwise fun a b => Disjoint
    ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
    ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
  (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    ⊆ interior K)

/-- The actual outer or inner component of the punctured boundary as an open
submanifold. `none` selects the outer frontier and `some a` the a-th sphere. -/
def puncturedBoundaryPiece (i : Option A) :
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    TopologicalSpace.Opens (BoundaryManifold (𝓡∂ (n+1))
      ↥(K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) := by
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  have hP : IsClosed (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
    hK.inter (isOpen_iUnion fun a => (c a).isOpen_chart_image_ball).isClosed_compl
  let e := D.boundaryFrontierHomeomorph hP
  exact ⟨{x | x.val.val ∈ i.elim (frontier K)
    (fun a => (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)},
    ((BallChart.isClopen_punctured_frontier_piece hK c hdisj hinside i).preimage e.continuous).isOpen⟩

/-- Removing balls strictly inside a closed smooth domain leaves its outer
boundary smoothly unchanged. Both directions are the identity in the ambient
manifold. -/
def puncturedOuterBoundaryDiffeomorph :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    BoundaryManifold (𝓡∂ (n+1)) K ≃ₘ⟮HasSmoothBoundary.boundaryModel (𝓡∂ (n+1)),
      HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))⟯ C.puncturedBoundaryPiece hK c hdisj hinside none := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  have hP : IsClosed (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
    hK.inter (isOpen_iUnion fun a => (c a).isOpen_chart_image_ball).isClosed_compl
  have hsub : frontier K ⊆ frontier
      (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := by
    rw [BallChart.frontier_punctured_domain hK c hdisj hinside]
    exact subset_union_left
  exact C.boundaryDiffeomorphOfFrontierSubset D hK hP hsub
    (C.puncturedBoundaryPiece hK c hdisj hinside none) (fun _ => Iff.rfl)

@[simp]
theorem puncturedOuterBoundaryDiffeomorph_apply_val :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ x : BoundaryManifold (𝓡∂ (n+1)) K,
      (C.puncturedOuterBoundaryDiffeomorph hK c hdisj hinside x).val.val.val = x.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro x
  rfl

@[simp]
theorem puncturedOuterBoundaryDiffeomorph_symm_apply_val :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ x : C.puncturedBoundaryPiece hK c hdisj hinside none,
      ((C.puncturedOuterBoundaryDiffeomorph hK c hdisj hinside).symm x).val.val = x.val.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro x
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
