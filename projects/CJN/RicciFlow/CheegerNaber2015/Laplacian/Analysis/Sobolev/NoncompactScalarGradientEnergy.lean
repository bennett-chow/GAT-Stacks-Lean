/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ScalarEvaluation
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic

/-! Identifying canonical scalar tensor energy with the actual metric gradient. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Spectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The scalar covariant derivative is the actual differential one-form. -/
theorem scalar_covGrad_eq_differential_noncompact
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) (x : M) :
    (covGrad g 0 0 S).toSection x (unitZeroSec (I := I) (M := M) x) =
      differential1FormFun (I := I) (TensorRSField.scalar0 S.toSection) x := by
  apply tensor0SSpace_ext
  intro v
  have hv : v = fun _ => v 0 := funext (fun i => congrArg v (by omega))
  rw [hv]
  rw [differential1FormFun_apply_eq_mvfderiv]
  exact covGrad_scalar0_apply g S x (v 0)

/-- The actual scalar gradient energy agrees with the canonical tensor L2 norm. -/
theorem scalar_covGrad_norm_sq_energy_noncompact
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) :
    ‖covGrad g 0 0 S‖ ^ 2 =
      ∫ x, g.inner x (gradFun g (TensorRSField.scalar0 S.toSection) x)
        (gradFun g (TensorRSField.scalar0 S.toSection) x)
        ∂riemannianVolumeMeasure I M g := by
  rw [SmoothCcTensor.norm_sq_eq_inner_self]
  unfold tensorL2Inner
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [SmoothCcTensor.toFun_apply, tensorInnerPointwise_eq_inner0S,
    scalar_covGrad_eq_differential_noncompact,
    DifferentialGeometry.Geometry.Curvature.inner0S_differential1FormFun_pair_eq_grad_inner]
  rfl
end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
