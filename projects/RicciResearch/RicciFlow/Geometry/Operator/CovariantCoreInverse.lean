/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantCore

/-! Inverse of the canonical compact smooth covariant-tensor lift. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.TensorMetric
open scoped Manifold Topology ContDiff BigOperators

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [I.Boundaryless] in
/-- Recover a smooth covariant tensor by evaluating its scalar-domain
operator representative at the canonical unit scalar. -/
def compactTensorToCovariant (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : SmoothCcTensor g 0 s) : Tensor0SField (I := I) (M := M) ∞ s :=
  ⟨fun x => T.toSection x (unitZeroSec (I := I) x),
    T.toSection.contMDiff.clm_bundle_apply (unitZeroSec (I := I) (M := M)).contMDiff⟩

omit [I.Boundaryless] in
/-- Lifting the recovered covariant tensor returns the original compact
smooth representative, as an actual section. -/
theorem compactCovariantTensor_compactTensorToCovariant
    (g : SmoothRiemannianMetric I M) {s : ℕ} (T : SmoothCcTensor g 0 s) :
    compactCovariantTensor g (compactTensorToCovariant g T) = T := by
  apply smoothCcTensor_ext_of_unitModel g
  intro x
  change Tensor0SSpace.toModel
    ((compactCovariantTensor g (compactTensorToCovariant g T)).toSection x
      (unitZeroSec (I := I) x)) = _
  rw [compactCovariantTensor_apply_unit]
  rfl

omit [I.Boundaryless] in
/-- Recovering the covariant tensor after lifting it is the identity. -/
theorem compactTensorToCovariant_compactCovariantTensor
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (I := I) (M := M) ∞ s) :
    compactTensorToCovariant g (compactCovariantTensor g T) = T := by
  apply ContMDiffSection.ext
  intro x
  exact compactCovariantTensor_apply_unit g T x

end RicciFlow.Geometry.Operator
