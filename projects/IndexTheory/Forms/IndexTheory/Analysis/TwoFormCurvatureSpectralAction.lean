import IndexTheory.Analysis.TwoFormCurvatureSpectrum
import IndexTheory.Analysis.HilbertBasisDiagonalOperator

/-! # Spectral coefficients of the actual curvature resolvent -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M)

/-- The actual shifted resolvent has its expected coefficient action on arbitrary L² forms. -/
theorem twoFormCurvatureShiftedResolvent_repr_apply
    (f : (tensorL2AlternatingProjection g 2).range)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (twoFormCurvatureShiftedResolventEigenbasis g).repr
        (twoFormCurvatureShiftedResolvent g f) i =
      (i.1 : ℝ) * (twoFormCurvatureShiftedResolventEigenbasis g).repr f i := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).repr_apply_of_isSymmetric
    (twoFormCurvatureShiftedResolvent g)
    (twoFormCurvatureShiftedResolvent_isSelfAdjoint g).isSymmetric
    (fun j => (j.1 : ℝ)) (twoFormCurvatureShiftedResolventEigenbasis_apply g) f i

end IndexTheory.Analysis
