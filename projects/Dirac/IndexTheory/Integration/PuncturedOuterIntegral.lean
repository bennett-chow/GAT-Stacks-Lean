import IndexTheory.Topology.PuncturedBoundaryDiffeomorph
import IndexTheory.Topology.BoundaryOrientationNested
import IndexTheory.Integration.TopFormOpenRestriction
import IndexTheory.Integration.TopFormChangeVariables

/-! # The outer boundary integral after removing interior balls -/

noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} [NeZero n] {A M : Type*} [Finite A] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}
  (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K) (hK : IsCompact K)
  (c : A → BallChart (n+1) (𝓡 (n+1)) M)
  (hdisj : Pairwise fun a b => Disjoint
    ((c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2)
    ((c b).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 2))
  (hinside : ∀ a, (c a).chart '' closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    ⊆ interior K)
  (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
  (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))

/-- The outer piece of the punctured boundary has the original boundary's
integral under its actual ambient identification. In particular its sign is
positive for the two outward-first boundary orientations. -/
theorem integralTopForm_punctured_outer_boundary :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
    let B := BoundaryManifold (𝓡∂ (n+1)) P
    let J := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
    let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric
      (D.inducedMetric g)
    let oB := IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)
    ∀ β : DifferentialForm J B n,
      IndexTheory.integralTopFormOn gB oB β {x : B | x.val.val ∈ frontier K} =
        IndexTheory.integralTopForm
          (DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric
            (C.inducedMetric g))
          (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
          (DifferentialForm.pullback (C.puncturedOuterBoundaryDiffeomorph hK.isClosed c hdisj hinside)
            (C.puncturedOuterBoundaryDiffeomorph hK.isClosed c hdisj hinside).contMDiff
            (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
  dsimp only
  intro β
  let B := BoundaryManifold (𝓡∂ (n+1)) P
  let J := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
  let BC := BoundaryManifold (𝓡∂ (n+1)) K
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp
    (((𝓡∂ (n+1)).isClosed_boundary (M := P) (n := ∞) (by simp)).isCompact)
  let _ : CompactSpace BC := isCompact_iff_compactSpace.mp
    (((𝓡∂ (n+1)).isClosed_boundary (M := K) (n := ∞) (by simp)).isCompact)
  let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric
    (D.inducedMetric g)
  let oB := IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o)
  let U := C.puncturedBoundaryPiece hK.isClosed c hdisj hinside none
  let F := C.puncturedOuterBoundaryDiffeomorph hK.isClosed c hdisj hinside
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J U.isOpen)
  have hF := C.boundaryDiffeomorph_preservesOrientation_of_subset D sdiff_subset g o U F
    (C.puncturedOuterBoundaryDiffeomorph_apply_val hK.isClosed c hdisj hinside)
  have h := IndexTheory.integralTopForm_pullback
    (DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric
      (C.inducedMetric g)) (gB.restrictOpen U) F
    (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
    (oB.restrictOpen U) hF
    (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)
  rw [IndexTheory.integralTopForm_restrictOpen] at h
  exact h.symm

/-- Restricting the same ambient form to the original or punctured domain
produces exactly the same outer boundary integral. The equality of the two
pullbacks follows from the actual ambient point maps. -/
theorem integralTopForm_punctured_outer_boundary_pullback
    (α : DifferentialForm (𝓡 (n+1)) M n) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
    let D := C.punctureBalls c hdisj hinside
    let _ := D.toChartedSpace
    let _ := D.isManifold
    let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
    let B := BoundaryManifold (𝓡∂ (n+1)) P
    IndexTheory.integralTopFormOn
      (DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric
        (D.inducedMetric g))
      (IndexTheory.boundaryOrientation (D.inducedMetric g) (D.orientation o))
      (DifferentialForm.pullback
        ((Subtype.val : P → M) ∘ boundaryInclusion (𝓡∂ (n+1)) P)
        (D.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α)
      {x : B | x.val.val ∈ frontier K} =
    IndexTheory.integralTopForm
      (DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric
        (C.inducedMetric g))
      (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback
        ((Subtype.val : K → M) ∘ boundaryInclusion (𝓡∂ (n+1)) K)
        (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let P := K \ ⋃ a, (c a).chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_punctureBalls hK c)
  dsimp only
  rw [C.integralTopForm_punctured_outer_boundary hK c hdisj hinside g o]
  congr 1
  rw [← DifferentialForm.pullback_comp, ← DifferentialForm.pullback_comp]
  congr 1

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
