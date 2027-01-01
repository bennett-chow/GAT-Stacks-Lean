import Continuation.SignatureGeometricHeatTrace.Eigenforms
import Continuation.SignatureGeometricHeatKernel.Evaluation

/-! Positive-time smooth heat on the original Hilbert basis. -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M]

/-- The smooth heat evolution of an actual basis vector is its smooth
representative multiplied by the corresponding heat weight. -/
theorem smoothTwoFormHeatSemigroup_eigenbasis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    smoothTwoFormHeatSemigroup g o t ht (twoFormCurvatureShiftedResolventEigenbasis g i) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) •
        hodgeTwoFormEigenform g o i := by
  let J := smoothFormToAlternatingL2 g 2
  let b := twoFormCurvatureShiftedResolventEigenbasis g i
  let α := hodgeTwoFormEigenform g o i
  let w := Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)
  have hr : J (w • α) = w • b := (J.map_smul w α).trans
    (congrArg (w • ·) (hodgeTwoFormEigenform_toL2 g o i))
  exact smoothFormToAlternatingL2_injective g 2
    ((smoothFormToAlternatingL2_smoothTwoFormHeatSemigroup g o t ht b).trans
      ((twoFormHeatSemigroup_apply_basis g o ht.le i).trans hr.symm))

end IndexTheory.Analysis
