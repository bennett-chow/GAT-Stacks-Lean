/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralScalarRealization
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ScalarEvaluation
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.IteratedCovariantDerivative
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

/-! Differentiation along a fixed smooth vector field as a bounded scalar
Sobolev operator, with its exact pointwise realization. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Differentiation along a smooth vector field loses one Sobolev derivative. -/
def scalarHsDirectionalDerivative (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (k : ℕ) :
    TensorHs g 0 0 ((k + 1 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 (k : ℝ) :=
  (appHs g 1 0 k (covectorEvaluationCcTensor g X)).comp
    ((iterCovGradHs g 0 1 k).comp
      (TensorHs.castEquiv (by push_cast; ring : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + (1 : ℕ))
        ).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The bounded operator agrees with the actual directional derivative of
a scalar function on the manifold. -/
theorem scalarHsDirectionalDerivative_smoothScalarToHs
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (k : ℕ)
    (u : C^∞⟮I, M; ℝ⟯) :
    scalarHsDirectionalDerivative g X k (smoothScalarToHs g ((k + 1 : ℕ) : ℝ) u) =
      smoothScalarToHs g (k : ℝ)
        ⟨tangentSectionAction X u, tangentSectionAction_contMDiff X u.contMDiff⟩ := by
  let d : C^∞⟮I, M; ℝ⟯ :=
    ⟨tangentSectionAction X u, tangentSectionAction_contMDiff X u.contMDiff⟩
  have hd : operatorFieldApply g 1 0 (covectorEvaluationCcTensor g X)
      (iteratedCovGrad g 0 0 1 (scalarCc g u)) = scalarCc g d := by
    apply SmoothCcTensor.ext_scalar0
    funext x
    change TensorRSField.scalar0
      (operatorFieldApply g 1 0 (covectorEvaluationCcTensor g X)
        (covGrad g 0 0 (scalarCc g u))).toSection x = _
    rw [scalar0_covectorEvaluationCcTensor_covGrad, scalar0_scalarCc, scalar0_scalarCc]
    rfl
  change appHs g 1 0 k (covectorEvaluationCcTensor g X)
    (iterCovGradHs g 0 1 k (TensorHs.castEquiv _ (smoothScalarToHs g _ u))) =
      ccTensorToHs g 0 (k : ℝ) (scalarCc g d)
  rw [castEquiv_smoothScalarToHs, smoothScalarToHs_apply,
    iterCovGradHs_apply_ccTensorToHs, appHs_apply_ccTensorToHs, hd]

/-- Differentiation along a fixed target vector field preserves smooth
parameter dependence, with the expected one-order loss in Sobolev norm. -/
theorem contDiffOn_smoothScalarToHs_tangentSectionAction
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (k : ℕ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set V) (f : V → C^∞⟮I, M; ℝ⟯)
    (hf : ContDiffOn ℝ ∞ (fun p => smoothScalarToHs g ((k + 1 : ℕ) : ℝ) (f p)) U) :
    ContDiffOn ℝ ∞ (fun p => smoothScalarToHs g (k : ℝ)
      ⟨tangentSectionAction X (f p), tangentSectionAction_contMDiff X (f p).contMDiff⟩) U := by
  apply ((scalarHsDirectionalDerivative g X k).contDiff.comp_contDiffOn hf).congr
  intro p _
  exact (scalarHsDirectionalDerivative_smoothScalarToHs g X k (f p)).symm

end RicciFlow.Analysis
