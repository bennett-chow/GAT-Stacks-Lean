import IndexTheory.Integration.CylinderBoundaryIntegral
import IndexTheory.Topology.CylinderSlices
import IndexTheory.Integration.BoundaryStokes
import IndexTheory.Tensor.ExteriorPullbackInterior
import DifferentialGeometry.Geometry.Metric.Product
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # Stokes formula on a smooth closed cylinder -/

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
  {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [BoundarylessManifold J N]

/-- The integral difference across the two faces of a smooth cylinder is the
integral of the pulled-back exterior derivative, with time-first orientation. -/
theorem integralTopForm_pullback_sub_eq_of_cylinder
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3)
    (η : DifferentialForm J N 3) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace ↥(univ ×ˢ Icc a b : Set (M × ℝ)) :=
      isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
    ∀ (f : C^∞⟮𝓡∂ 4, ↥(univ ×ˢ Icc a b : Set (M × ℝ)); J, N⟯),
      IndexTheory.integralTopForm g o
        (DifferentialForm.pullback (f ∘ C.cylinderSlice b ⟨hab.le,le_rfl⟩)
          (f.contMDiff.comp (C.cylinderSlice b ⟨hab.le,le_rfl⟩).contMDiff) η) -
      IndexTheory.integralTopForm g o
        (DifferentialForm.pullback (f ∘ C.cylinderSlice a ⟨le_rfl,hab.le⟩)
          (f.contMDiff.comp (C.cylinderSlice a ⟨le_rfl,hab.le⟩).contMDiff) η) =
      IndexTheory.integralTopForm (C.inducedMetric (g.prod (euclideanMetric (E := ℝ))))
        (C.orientation (IndexTheory.timeFirstOrientation g o))
        (DifferentialForm.pullback f f.contMDiff (DifferentialForm.exteriorDerivative η)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let K := ↥(univ ×ˢ Icc a b : Set (M × ℝ))
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ.prod isCompact_Icc)
  dsimp only
  intro f
  let q := g.prod (euclideanMetric (E := ℝ))
  let oK := C.orientation (IndexTheory.timeFirstOrientation g o)
  let α := DifferentialForm.pullback f f.contMDiff η
  have hStokes := IndexTheory.integralTopForm_eq_boundary_of_exteriorDerivativeAtInterior
    (C.inducedMetric q) oK α
    (DifferentialForm.pullback f f.contMDiff (DifferentialForm.exteriorDerivative η)) (by
      intro x hx
      exact DifferentialForm.exteriorDerivativeAtInterior_pullback f f.contMDiff η x hx)
  rw [C.integralTopForm_cylinder_boundary hab q g o] at hStokes
  have hU : DifferentialForm.pullback (C.cylinderUpperBoundaryDiffeomorph hab)
        (C.cylinderUpperBoundaryDiffeomorph hab).contMDiff
        (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val
          (DifferentialForm.pullback (boundaryInclusion (𝓡∂ 4) K) boundaryInclusion_contMDiff α)) =
      DifferentialForm.pullback (f ∘ C.cylinderSlice b ⟨hab.le,le_rfl⟩)
        (f.contMDiff.comp (C.cylinderSlice b ⟨hab.le,le_rfl⟩).contMDiff) η := by
    simp only [α, ← DifferentialForm.pullback_comp]
    rfl
  have hL : DifferentialForm.pullback (C.cylinderLowerBoundaryDiffeomorph hab)
        (C.cylinderLowerBoundaryDiffeomorph hab).contMDiff
        (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val
          (DifferentialForm.pullback (boundaryInclusion (𝓡∂ 4) K) boundaryInclusion_contMDiff α)) =
      DifferentialForm.pullback (f ∘ C.cylinderSlice a ⟨le_rfl,hab.le⟩)
        (f.contMDiff.comp (C.cylinderSlice a ⟨le_rfl,hab.le⟩).contMDiff) η := by
    simp only [α, ← DifferentialForm.pullback_comp]
    rfl
  rw [hU,hL] at hStokes
  exact hStokes.symm

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
