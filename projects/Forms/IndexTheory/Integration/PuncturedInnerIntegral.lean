import IndexTheory.Topology.PuncturedInnerOrientation
import IndexTheory.Integration.TopFormOpenRestriction
import IndexTheory.Integration.TopFormChangeVariables

/-! # The negative sign of integration over actual inner boundary pieces -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {A M : Type*} [Finite A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- A top form on the actual punctured boundary integrates over an inner piece
as the negative of its pullback by the actual positive chart sphere. -/
theorem integralTopForm_punctured_inner_boundary
    (hn : 1 ≤ n) (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K)
    (hK : IsCompact K)
    (c : A → BallChart (n+1) (𝓡 (n+1)) M)
    (hdisj : Pairwise fun a b => Disjoint
      ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
      ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
    (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
      ⊆ interior K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (o : ManifoldOrientation (𝓡 (n+1)) M (n+1)) (a : A)
    (hpos : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
      Orientation.map (Fin (n+1))
        (((c a).chart.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞
          ((c a).sphere_subset_source z.property)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation = o.orientation ((c a).chart z.val))
    (σ : SmoothRiemannianMetric (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    let _ : NeZero n := ⟨by omega⟩
    let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
    let B := BoundaryManifold (𝓡∂ (n+1)) P
    let J := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
    let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (D.inducedMetric g)
    let oB := IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)
    ∀ β : DifferentialForm J B n,
      IndexTheory.integralTopFormOn gB oB β
        {x : B | x.val.val ∈ (c a).chart '' sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1} =
      -IndexTheory.integralTopForm σ (sphereOrientation n hn)
        (DifferentialForm.pullback (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a)
          (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a).contMDiff
          (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) := by
  let _ : NeZero n := ⟨by omega⟩
  let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
  dsimp only
  intro β
  let B := BoundaryManifold (𝓡∂ (n+1)) P
  let J := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp
    (((𝓡∂ (n+1)).isClosed_boundary (M := P) (n := ∞) (by simp)).isCompact)
  let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (D.inducedMetric g)
  let oB := IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)
  let U := C.puncturedBoundaryPiece hK.isClosed c hdisj hinside (some a)
  let F := C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J U.isOpen)
  have hF := C.puncturedInnerBoundaryDiffeomorph_preservesOppositeOrientation hn hK.isClosed
    g o c hdisj hinside a hpos
  have h := IndexTheory.integralTopForm_pullback σ (gB.restrictOpen U) F
    (sphereOrientation n hn).opposite (oB.restrictOpen U) hF
    (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)
  rw [IndexTheory.integralTopForm_restrictOpen,IndexTheory.integralTopForm_opposite] at h
  exact h.symm

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
