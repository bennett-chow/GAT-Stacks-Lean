import IndexTheory.Geometry.CompactChernGaussBonnet
import IndexTheory.Geometry.CurvatureScaling4

noncomputable section
open Bundle Manifold Set Module
open scoped Manifold ContDiff Topology Matrix
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- On the same compact smooth domain, constant positive metric scaling
preserves the angular integral of the actual outward unit normal. No boundary
form identity or integral identity is supplied as a hypothesis. -/
theorem AngularForm.integral_outwardNormal_scaleMetric {K : Set M}
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    integralTopForm (inducedMetric (C.inducedMetric (scaleMetric c hc g)))
      (boundaryOrientation (C.inducedMetric (scaleMetric c hc g)) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap (scaleMetric c hc g))
        (C.outwardUnitNormalMap (scaleMetric c hc g)).contMDiff
        (AngularForm.four (scaleMetric c hc g) o)) =
    integralTopForm (inducedMetric (C.inducedMetric g))
      (boundaryOrientation (C.inducedMetric g) (C.orientation o))
      (DifferentialForm.pullback (C.outwardUnitNormalMap g)
        (C.outwardUnitNormalMap g).contMDiff (AngularForm.four g o)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have ha := (chernGaussBonnet_compact_domain C hK (scaleMetric c hc g) o).2
  have hb := (chernGaussBonnet_compact_domain C hK g o).2
  rw [EulerForm.integralTopFormOn_four_scaleMetric c hc g o K hK.isClosed.measurableSet] at ha
  linarith

end IndexTheory
