/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
import DifferentialGeometry.Tensor.RSTensor.RankZero

/-!
# Compact scalar functions as rank-zero tensors

The canonical scalar lift preserves scalar evaluation and both raw and
topological support in the native compact smooth tensor core.
-/

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.L2.SmoothCcTensor

open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem scalarLift_model_eq_zero_iff
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    TensorRSSpace.toModel
      ((Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞ x) = 0 ↔ f x = 0 := by
  constructor
  · intro h
    have hval := congrArg (fun T : TensorRSModel 0 0 ℝ E =>
      T (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1)
        Fin.elim0) h
    have heval :
        (TensorRSSpace.toModel
          ((Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞ x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1))
            Fin.elim0 =
          TensorRSField.scalar0
            ((Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞) x := by
      unfold TensorRSField.scalar0 TensorRSField.rs0
      simp only [Tensor0SField.toScalarField]
      rfl
    rw [heval, TensorRSField.scalar0, TensorRSField.rs0_toRS0,
      Tensor0SField.toScalarField_fromScalarField] at hval
    exact hval
  · intro hx
    have hA : Tensor0SField.fromScalarField ∞ f hf x = 0 := by
      apply ContinuousMultilinearMap.ext
      intro v
      change f x = 0
      exact hx
    have hS : (Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞ x = 0 := by
      apply ContinuousLinearMap.ext
      intro c
      rw [Tensor0SField.toRS0_apply, hA, smul_zero]
      rfl
    rw [hS, TensorRSSpace.toModel_zero]

private theorem scalarLift_support
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Function.support (fun x => TensorRSSpace.toModel
      ((Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞ x)) =
      Function.support f := by
  ext x
  exact not_congr (scalarLift_model_eq_zero_iff f hf x)

/-- The canonical rank-zero tensor lift of a smooth compactly supported scalar. -/
def ofScalar (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    SmoothCcTensor g 0 0 where
  toSection := (Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞
  hasCompactSupport := by
    change IsCompact (closure (Function.support _))
    rw [scalarLift_support]
    exact hfc

/-- The lift uses the native scalar section and its canonical mixed-tensor lift. -/
theorem ofScalar_toSection (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    (ofScalar g f hf hfc).toSection =
      (Tensor0SField.fromScalarField ∞ f hf).toTensorRSField ∞ := rfl

/-- Scalar evaluation recovers the supplied function exactly. -/
@[simp] theorem scalar0_ofScalar (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    TensorRSField.scalar0 (ofScalar g f hf hfc).toSection = f := by
  rw [ofScalar_toSection, TensorRSField.scalar0, TensorRSField.rs0_toRS0,
    Tensor0SField.toScalarField_fromScalarField]

/-- The raw support of the model-valued tensor representative is unchanged. -/
@[simp] theorem support_ofScalar (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Function.support (ofScalar g f hf hfc).toFun = Function.support f :=
  scalarLift_support f hf

/-- The topological support of the model-valued tensor representative is unchanged. -/
@[simp] theorem tsupport_ofScalar (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    tsupport (ofScalar g f hf hfc).toFun = tsupport f := by
  change closure (Function.support _) = closure (Function.support _)
  rw [support_ofScalar]

end DifferentialGeometry.Integral.L2.SmoothCcTensor
