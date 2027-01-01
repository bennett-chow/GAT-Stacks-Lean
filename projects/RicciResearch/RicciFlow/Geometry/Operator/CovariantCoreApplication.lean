/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantCore
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.Covariant
import DifferentialGeometry.Tensor.RSTensor.Field

/-! Applying an actual smooth bundle coefficient commutes with the
canonical compact representation of covariant tensors. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- The compact-core bundle application represents the actual pointwise
application of the smooth coefficient to the covariant tensor field. -/
theorem operatorFieldApply_compactCovariantTensor
    (q : SmoothRiemannianMetric I M) (r s : ℕ) (V : SmoothCcTensor q r s)
    (A : Tensor0SField (I := I) (M := M) ∞ r) :
    operatorFieldApply q r s V (compactCovariantTensor q A) =
      compactCovariantTensor q (tensorRSFieldApplyInput ∞ V.toSection A) := by
  apply smoothCcTensor_ext_of_unitModel q
  intro x
  change Tensor0SSpace.toModel
    ((operatorFieldApply q r s V (compactCovariantTensor q A)).toSection x
      (unitZeroSec (I := I) x)) =
    Tensor0SSpace.toModel
      ((compactCovariantTensor q (tensorRSFieldApplyInput ∞ V.toSection A)).toSection x
        (unitZeroSec (I := I) x))
  rw [operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    compactCovariantTensor_apply_unit, compactCovariantTensor_apply_unit,
    tensorRSField_applyInput_apply]

end RicciFlow.Geometry.Operator
