import IndexTheory.Topology.CylinderFaceOrientation
import IndexTheory.Integration.TopFormOpenRestriction
import IndexTheory.Integration.TopFormChangeVariables

/-! # The boundary integral of a cylinder is the upper integral minus the lower -/

noncomputable section
open Bundle Manifold Set Module MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {a b : ℝ} (hab : a < b)
  (C : SmoothBoundaryAtlas ((𝓡 3).prod 𝓘(ℝ, ℝ)) 4
    (univ ×ˢ Icc a b : Set (M × ℝ)))

/-- Stokes' cylinder boundary sign, with the actual outward-first orientation.
The form is arbitrary on the boundary; both face parametrizations are the
literal inclusions into the same cylinder. -/
theorem integralTopForm_cylinder_boundary
    (q : SmoothRiemannianMetric ((𝓡 3).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc a b : Set (M × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    let B := BoundaryManifold (𝓡∂ 4) ↥(univ ×ˢ Icc a b : Set (M × ℝ))
    let J := HasSmoothBoundary.boundaryModel (𝓡∂ 4)
    let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (C.inducedMetric q)
    let oB := IndexTheory.boundaryOrientation (C.inducedMetric q)
      (C.orientation (IndexTheory.timeFirstOrientation g o))
    ∀ (β : DifferentialForm J B 3),
      IndexTheory.integralTopForm gB oB β =
        IndexTheory.integralTopForm g o
          (DifferentialForm.pullback (C.cylinderUpperBoundaryDiffeomorph hab)
            (C.cylinderUpperBoundaryDiffeomorph hab).contMDiff
            (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) -
        IndexTheory.integralTopForm g o
          (DifferentialForm.pullback (C.cylinderLowerBoundaryDiffeomorph hab)
            (C.cylinderLowerBoundaryDiffeomorph hab).contMDiff
            (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  dsimp only
  intro β
  let B := BoundaryManifold (𝓡∂ 4) K
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp
    (((𝓡∂ 4).isClosed_boundary (M := K) (n := ∞) (by simp)).isCompact)
  let J := HasSmoothBoundary.boundaryModel (𝓡∂ 4)
  let gB := DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (C.inducedMetric q)
  let oB := IndexTheory.boundaryOrientation (C.inducedMetric q)
    (C.orientation (IndexTheory.timeFirstOrientation g o))
  let L := C.cylinderLowerBoundary hab
  let U := C.cylinderUpperBoundary hab
  let _ : SigmaCompactSpace L := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J L.isOpen)
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J U.isOpen)
  let _ : MeasurableSpace B := borel B
  let _ : BorelSpace B := ⟨rfl⟩
  have hL := IndexTheory.integralTopForm_pullback g (gB.restrictOpen L)
    (C.cylinderLowerBoundaryDiffeomorph hab) o.opposite (oB.restrictOpen L)
    (C.cylinderLowerBoundaryDiffeomorph_preservesOrientation hab q g o)
    (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)
  have hU := IndexTheory.integralTopForm_pullback g (gB.restrictOpen U)
    (C.cylinderUpperBoundaryDiffeomorph hab) o (oB.restrictOpen U)
    (C.cylinderUpperBoundaryDiffeomorph_preservesOrientation hab q g o)
    (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)
  rw [IndexTheory.integralTopForm_opposite,
    IndexTheory.integralTopForm_restrictOpen] at hL
  rw [IndexTheory.integralTopForm_restrictOpen] at hU
  have hs : IndexTheory.integralTopForm gB oB β =
      IndexTheory.integralTopFormOn gB oB β L +
      IndexTheory.integralTopFormOn gB oB β U := by
    have hi := IndexTheory.integrable_topFormDensity gB oB β
    have h := setIntegral_union (C.cylinder_boundary_faces_disjoint hab)
      U.isOpen.measurableSet hi.integrableOn hi.integrableOn
    rw [C.cylinder_boundary_faces_cover hab] at h
    simpa only [IndexTheory.integralTopForm, IndexTheory.integralTopFormOn, setIntegral_univ] using h
  rw [hs, ← hL, ← hU]
  ring

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
