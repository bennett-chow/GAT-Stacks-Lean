/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantCoreInverse
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing

/-! Canonical covariant tensors and the actual geometric L² norm. -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff RealInnerProductSpace

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- The canonical conversion from scalar-domain compact tensors to smooth
covariant tensors is a real linear equivalence on a closed manifold. -/
def compactTensorToCovariantEquiv (g : SmoothRiemannianMetric I M) (s : ℕ) :
    SmoothCcTensor g 0 s ≃ₗ[ℝ] Tensor0SField (I := I) (M := M) ∞ s where
  toFun := compactTensorToCovariant g
  invFun := compactCovariantTensor g
  left_inv := compactCovariantTensor_compactTensorToCovariant g
  right_inv := compactTensorToCovariant_compactCovariantTensor g
  map_add' _ _ := by
    apply ContMDiffSection.ext
    intro x
    rfl
  map_smul' _ _ := by
    apply ContMDiffSection.ext
    intro x
    rfl

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompactSpace M] in
/-- The geometric integral of the squared covariant norm is exactly the
squared L² norm of its canonical compact smooth representative. -/
theorem integral_normSq_compactTensorToCovariant
    (g : SmoothRiemannianMetric I M) (s : ℕ) (T : SmoothCcTensor g 0 s) :
    (∫ x, normSq0S g x s (compactTensorToCovariant g T x)
      ∂riemannianVolumeMeasure I M g) = ‖T‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SmoothCcTensor.inner_def]
  change (∫ x, normSq0S g x s (compactTensorToCovariant g T x)
      ∂riemannianVolumeMeasure I M g) =
    ∫ x, tensorInnerPointwise g 0 s x (T.toFun x) (T.toFun x)
      ∂riemannianVolumeMeasure I M g
  apply integral_congr_ae
  filter_upwards [] with x
  rw [SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S, normSq0S_eq_inner]
  rfl

end RicciFlow.Analysis.Sobolev
