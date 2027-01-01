/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralEvaluation
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ScalarEvaluation

/-! Bounded point evaluation of a covector on a fixed smooth vector field,
with its actual smooth-core value. -/

noncomputable section
open Set Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Evaluate a Sobolev covector at a point against a fixed smooth vector
field, above the scalar Sobolev embedding threshold. -/
def covectorHsEvaluation (g : SmoothRiemannianMetric I M) (k : ℕ)
    (hk : Module.finrank ℝ E / 2 + 1 ≤ k)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    TensorHs g 0 1 (k : ℝ) →L[ℝ] ℝ :=
  (scalarHsEvaluation g k hk x).comp (appHs g 1 0 k (covectorEvaluationCcTensor g X))

/-- On the canonical smooth core, Sobolev evaluation is actual covector
application, with no almost-everywhere exception. -/
theorem covectorHsEvaluation_ccTensorToHs (g : SmoothRiemannianMetric I M) (k : ℕ)
    (hk : Module.finrank ℝ E / 2 + 1 ≤ k)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (T : SmoothCcTensor g 0 1) :
    covectorHsEvaluation g k hk X x (ccTensorToHs g 1 (k : ℝ) T) =
      Tensor0SSpace.eval (T.toSection x (unitZeroSec (I := I) x)) (fun _ => X x) := by
  rw [covectorHsEvaluation, ContinuousLinearMap.comp_apply, appHs_apply_ccTensorToHs]
  let A := operatorFieldApply g 1 0 (covectorEvaluationCcTensor g X) T
  let u : C^∞⟮I, M; ℝ⟯ :=
    ⟨TensorRSField.scalar0 A.toSection, TensorRSField.scalar0_smooth A.toSection⟩
  have hA : scalarCc g u = A := SmoothCcTensor.ext_scalar0 (scalar0_scalarCc g u)
  change scalarHsEvaluation g k hk x (ccTensorToHs g 0 (k : ℝ) A) = _
  rw [← hA, ← smoothScalarToHs_apply, scalarHsEvaluation_smoothScalarToHs]
  exact scalar0_covectorEvaluationCcTensor_apply g X T x

/-- Sobolev differentiation of a smooth covector family implies its actual
pointwise derivative after evaluation against any fixed smooth vector field. -/
theorem hasDerivWithinAt_covector_evaluation_of_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (hk : Module.finrank ℝ E / 2 + 1 ≤ k)
    (F : ℝ → SmoothCcTensor g 0 1) (D : SmoothCcTensor g 0 1)
    {S : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt (fun r => ccTensorToHs g 1 (k : ℝ) (F r))
      (ccTensorToHs g 1 (k : ℝ) D) S t)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    HasDerivWithinAt (fun r => Tensor0SSpace.eval
      ((F r).toSection x (unitZeroSec (I := I) x)) (fun _ => X x))
      (Tensor0SSpace.eval (D.toSection x (unitZeroSec (I := I) x)) (fun _ => X x)) S t := by
  have h := (covectorHsEvaluation g k hk X x).hasFDerivAt.comp_hasDerivWithinAt t hd
  simpa only [Function.comp_def, covectorHsEvaluation_ccTensorToHs] using h

/-- The pointwise derivative holds against every tangent vector, without
requiring a global frame or passing to almost-everywhere representatives. -/
theorem hasDerivWithinAt_covector_apply_of_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (hk : Module.finrank ℝ E / 2 + 1 ≤ k)
    (F : ℝ → SmoothCcTensor g 0 1) (D : SmoothCcTensor g 0 1)
    {S : Set ℝ} {t : ℝ}
    (hd : HasDerivWithinAt (fun r => ccTensorToHs g 1 (k : ℝ) (F r))
      (ccTensorToHs g 1 (k : ℝ) D) S t)
    (x : M) (v : TangentSpace I x) :
    HasDerivWithinAt (fun r => Tensor0SSpace.eval
      ((F r).toSection x (unitZeroSec (I := I) x)) (fun _ => v))
      (Tensor0SSpace.eval (D.toSection x (unitZeroSec (I := I) x)) (fun _ => v)) S t := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  subst hX
  exact hasDerivWithinAt_covector_evaluation_of_ccTensorToHs g k hk F D hd X x

end RicciFlow.Analysis
