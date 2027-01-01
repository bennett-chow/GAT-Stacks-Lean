import IndexTheory.Integration.SmoothDomainMeasure
import IndexTheory.Integration.BoundaryStokes
import IndexTheory.Tensor.ExteriorPullbackInterior

/-! # Stokes on an actual compact smooth domain -/

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

noncomputable section

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {n : ℕ} [NeZero n] {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {K : Set M} (C : SmoothBoundaryAtlas I (n + 1) K) (hK : IsCompact K)

/-- Stokes on the same compact domain and its actual outward-oriented boundary.
The form and its exterior derivative are restrictions of the given ambient form. -/
theorem integralTopFormOn_exteriorDerivative_eq_boundary
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1))
    (α : DifferentialForm I M n) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    IndexTheory.integralTopFormOn g o (DifferentialForm.exteriorDerivative α) K =
      IndexTheory.integralTopForm (DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (C.inducedMetric g))
        (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback
          ((Subtype.val : K → M) ∘ boundaryInclusion (𝓡∂ (n + 1)) K)
          (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [← C.integralTopForm_inclusion hK.isClosed g o (DifferentialForm.exteriorDerivative α)]
  dsimp only
  rw [DifferentialForm.pullback_comp (IM := HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1)))
    (IN := 𝓡∂ (n + 1)) (IP := I)
    (boundaryInclusion (𝓡∂ (n + 1)) K) boundaryInclusion_contMDiff
    (Subtype.val : K → M) C.contMDiff_subtype_val α]
  apply IndexTheory.integralTopForm_eq_boundary_of_exteriorDerivativeAtInterior
  intro x hx
  exact DifferentialForm.exteriorDerivativeAtInterior_pullback
    (Subtype.val : K → M) C.contMDiff_subtype_val α x hx

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
