import IndexTheory.Integration.SmoothDomainMetric
import IndexTheory.Integration.BoundaryStokes
import IndexTheory.Tensor.ExteriorPullbackInterior

/-! # Stokes on a smooth compact domain, for any ambient model space -/

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

noncomputable section

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {K : Set M} (C : SmoothBoundaryAtlas I (n + 1) K) (hK : IsCompact K)

/-- Stokes for restrictions of ambient forms to the actual compact domain.
The interior derivative compatibility is proved from smooth pullback; it is
not a premise supplied by the consumer. This applies to product ambient models. -/
theorem integralTopForm_pullback_exteriorDerivative_eq_boundary
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1))
    (α : DifferentialForm I M n) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    IndexTheory.integralTopForm (C.inducedMetric g) (C.orientation o)
      (DifferentialForm.pullback (Subtype.val : K → M) C.contMDiff_subtype_val
        (DifferentialForm.exteriorDerivative α)) =
      IndexTheory.integralTopForm (DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary.inducedMetric (C.inducedMetric g))
        (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback
          ((Subtype.val : K → M) ∘ boundaryInclusion (𝓡∂ (n + 1)) K)
          (C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) α) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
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
