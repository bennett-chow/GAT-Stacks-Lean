/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantCoreL2
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators

/-! The canonical L² pairing of smooth covariant tensors is the actual
Riemannian integral of their pointwise tensor inner product. -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The L² completion preserves the geometric covariant-tensor pairing. -/
theorem inner_toL2_eq_integral_inner0S (g : SmoothRiemannianMetric I M) (s : ℕ)
    (S T : SmoothCcTensor g 0 s) :
    ⟪SmoothCcTensor.toL2 S, SmoothCcTensor.toL2 T⟫_ℝ =
      ∫ x, inner0S g x s (compactTensorToCovariant g S x)
        (compactTensorToCovariant g T x) ∂riemannianVolumeMeasure I M g := by
  rw [SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S]
  rfl

end RicciFlow.Analysis.Sobolev
