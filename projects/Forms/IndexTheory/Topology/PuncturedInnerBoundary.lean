import IndexTheory.Topology.PuncturedBoundaryDiffeomorph
import IndexTheory.Topology.ChartBallBoundary

/-! # Actual parametrizations of the inner boundaries of a punctured domain -/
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
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- The actual a-th coordinate sphere parametrizes the a-th inner boundary of
the punctured domain, with a smooth inverse given by that same ball chart. -/
def puncturedInnerBoundaryDiffeomorph (a : A) :
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 ≃ₘ⟮𝓡 n,
      HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))⟯
      C.puncturedBoundaryPiece hK c hdisj hinside (some a) := by
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let B := (c a).closedBallAtlas
  let _ := B.toChartedSpace
  let _ := B.isManifold
  have hP : IsClosed (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
    hK.inter (isOpen_iUnion fun a => (c a).isOpen_chart_image_ball).isClosed_compl
  have hsub : frontier ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) ⊆ frontier
      (K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := by
    rw [(c a).frontier_closedBall_image,BallChart.frontier_punctured_domain hK c hdisj hinside]
    exact fun x hx => Or.inr (mem_iUnion.mpr ⟨a,hx⟩)
  exact (c a).closedBallBoundaryDiffeomorph.trans
    (B.boundaryDiffeomorphOfFrontierSubset D (c a).isCompact_closedBall_image.isClosed hP hsub
      (C.puncturedBoundaryPiece hK c hdisj hinside (some a)) (fun x => by
        change x.val.val ∈ (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 ↔ _
        rw [(c a).frontier_closedBall_image]))

@[simp]
theorem puncturedInnerBoundaryDiffeomorph_apply_val (a : A)
    (z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    (C.puncturedInnerBoundaryDiffeomorph hK c hdisj hinside a z).val.val.val = (c a).chart z.val := rfl

@[simp]
theorem puncturedInnerBoundaryDiffeomorph_symm_apply_val (a : A) :
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ x : C.puncturedBoundaryPiece hK c hdisj hinside (some a),
      ((C.puncturedInnerBoundaryDiffeomorph hK c hdisj hinside a).symm x).val =
        (c a).chart.symm x.val.val.val := by
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro x
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
