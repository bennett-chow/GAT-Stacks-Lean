import IndexTheory.Integration.SmoothDomainStokes
import IndexTheory.Geometry.DiracPointwiseGreen

/-! # The signature Green identity on an actual compact smooth domain -/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {K : Set M} (C : SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Green's identity for the signature operator on the actual domain and its outward boundary.
Both forms are the restrictions of the given ambient smooth forms. -/
theorem setIntegral_dirac_green_domain (α β : FormsM) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∫ x in K, (tupleInnerAt g x ((signatureComplex4 g o).dirac α) β -
        tupleInnerAt g x α ((signatureComplex4 g o).dirac β))
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g =
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback
          ((Subtype.val : K → M) ∘ boundaryInclusion (𝓡∂ 4) K)
          (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) (diracBoundaryForm g o α β)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  rw [← C.integralTopFormOn_exteriorDerivative_eq_boundary hK g o (diracBoundaryForm g o α β)]
  unfold integralTopFormOn
  apply integral_congr_ae
  filter_upwards [] with x
  exact (density_d_diracBoundaryForm g o α β x).symm

end IndexTheory
