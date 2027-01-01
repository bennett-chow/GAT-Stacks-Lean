/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm

/-! Compact scalar functions as rank-zero compact tensor sections. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Scalar extraction preserves the support carried by a compact tensor. -/
theorem SmoothCcTensor.hasCompactSupport_scalar0
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) :
    HasCompactSupport (TensorRSField.scalar0 S.toSection) := by
  apply HasCompactSupport.of_support_subset_isCompact S.hasCompactSupport
  intro x hx
  apply subset_tsupport S.toFun
  rw [Function.mem_support] at hx ⊢
  intro hz
  apply hx
  unfold TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
  change (S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => E) (1 : ℝ)) Fin.elim0 = 0
  rw [hz]
  rfl

/-- Scalar-to-tensor construction preserves genuine compact support, including
on noncompact manifolds. -/
def SmoothCcTensor.ofScalar (g : SmoothRiemannianMetric I M)
    (f : compactlySupportedSmoothFunctions I M) : SmoothCcTensor g 0 0 where
  toSection := (Tensor0SField.fromScalarField ∞ f.val f.val.contMDiff).toTensorRSField ∞
  hasCompactSupport := by
    apply HasCompactSupport.of_support_subset_isCompact f.property
    intro x hx
    apply subset_tsupport f.val
    intro hzero
    apply hx
    have hz : Tensor0SField.fromScalarField ∞ (f.val : M → ℝ) f.val.contMDiff x = 0 := by
      apply tensor0SSpace_ext 0 x
      intro v
      simp [Tensor0SField.fromScalarField_apply, hzero]
    have ht : (Tensor0SField.fromScalarField ∞ (f.val : M → ℝ)
        f.val.contMDiff).toTensorRSField ∞ x = 0 := by
      apply ContinuousLinearMap.ext
      intro c
      simp only [Tensor0SField.toRS0_apply, hz, smul_zero, zero_apply]
    exact (congrArg TensorRSSpace.toModel ht).trans TensorRSSpace.toModel_zero

@[simp] theorem SmoothCcTensor.scalar0_ofScalar (g : SmoothRiemannianMetric I M)
    (f : compactlySupportedSmoothFunctions I M) :
    TensorRSField.scalar0 (SmoothCcTensor.ofScalar g f).toSection = f.val := by
  unfold TensorRSField.scalar0 SmoothCcTensor.ofScalar
  rw [TensorRSField.rs0_toRS0]
  exact Tensor0SField.toScalarField_fromScalarField ∞ f.val f.val.contMDiff

end DifferentialGeometry.Integral.L2
