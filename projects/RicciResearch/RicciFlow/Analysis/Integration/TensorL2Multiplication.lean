/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarMultiplication
import DifferentialGeometry.Analysis.Integration.L2.Hilbert.Operators

/-! Multiplication by a smooth real function on the actual geometric tensor
L² space of a compact manifold. The extension retains the smooth core. -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Scalar multiplication on actual smooth compactly supported tensors. -/
def smoothTensorScalarMul (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) : SmoothCcTensor g r s →ₗ[ℝ] SmoothCcTensor g r s where
  toFun := scalarSmul g r s ζ
  map_add' T U := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    change ζ x • (T.toSection x + U.toSection x) = _
    exact smul_add _ _ _
  map_smul' c T := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    change ζ x • (c • T.toSection x) = c • (ζ x • T.toSection x)
    exact smul_comm _ _ _

/-- Pointwise values of scalar multiplication retain the actual fibers. -/
theorem smoothTensorScalarMul_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (T : SmoothCcTensor g r s) (x : M) :
    (smoothTensorScalarMul g r s ζ T).toSection x = ζ x • T.toSection x := rfl

variable [CompactSpace M] [SigmaCompactSpace M]

/-- Smooth multiplication is bounded in the geometric L² norm on a compact manifold. -/
def smoothTensorScalarMulCLM (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) : SmoothCcTensor g r s →L[ℝ] SmoothCcTensor g r s :=
  let h := ζ.contMDiff.continuous.norm.bddAbove_range_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  (smoothTensorScalarMul g r s ζ).mkContinuous (max h.choose 0) (fun T =>
    norm_scalarSmul_le g r s ζ (le_max_right _ _)
      (fun x => (h.choose_spec ⟨x, rfl⟩).trans (le_max_left _ _)) T)

/-- Multiplication by a smooth scalar, extended to the actual tensor L² completion. -/
def tensorL2ScalarMul (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) : TensorL2 r s g →L[ℝ] TensorL2 r s g :=
  SmoothCcTensor.mapL2 (smoothTensorScalarMulCLM g r s ζ)

/-- The L² multiplier agrees with geometric multiplication on every smooth tensor. -/
theorem tensorL2ScalarMul_toL2 (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (T : SmoothCcTensor g r s) :
    tensorL2ScalarMul g r s ζ (SmoothCcTensor.toL2 T) =
      SmoothCcTensor.toL2 (smoothTensorScalarMul g r s ζ T) :=
  SmoothCcTensor.mapL2_apply_toL2 _ _

/-- Real scalar multiplication is symmetric for the actual geometric L² pairing. -/
theorem tensorL2ScalarMul_inner (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (T U : TensorL2 r s g) :
    ⟪tensorL2ScalarMul g r s ζ T, U⟫_ℝ =
      ⟪T, tensorL2ScalarMul g r s ζ U⟫_ℝ := by
  refine (SmoothCcTensor.denseRange_toL2 (g := g) (r := r) (s := s)).induction_on T ?_ ?_
  · exact isClosed_eq ((tensorL2ScalarMul g r s ζ).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  · intro A
    refine (SmoothCcTensor.denseRange_toL2 (g := g) (r := r) (s := s)).induction_on U ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner (tensorL2ScalarMul g r s ζ).continuous)
    · intro B
      rw [tensorL2ScalarMul_toL2, tensorL2ScalarMul_toL2,
        SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_toL2,
        SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
      apply integral_congr_ae
      filter_upwards [] with x
      change tensorInnerPointwise g r s x
          ((scalarSmul g r s ζ A).toFun x) (B.toFun x) =
        tensorInnerPointwise g r s x (A.toFun x) ((scalarSmul g r s ζ B).toFun x)
      rw [scalarSmul_toFun_apply, scalarSmul_toFun_apply,
        tensorInnerPointwise_smul_left, tensorInnerPointwise_smul_right]

/-- Pointwise reciprocal smooth multipliers are inverse on the full L² space. -/
theorem tensorL2ScalarMul_inverse (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ ξ : C^∞⟮I, M; ℝ⟯) (h : ∀ x, ζ x * ξ x = 1) (T : TensorL2 r s g) :
    tensorL2ScalarMul g r s ζ (tensorL2ScalarMul g r s ξ T) = T := by
  refine (SmoothCcTensor.denseRange_toL2 (g := g) (r := r) (s := s)).induction_on T ?_ ?_
  · exact isClosed_eq ((tensorL2ScalarMul g r s ζ).continuous.comp
      (tensorL2ScalarMul g r s ξ).continuous) continuous_id
  · intro A
    rw [tensorL2ScalarMul_toL2, tensorL2ScalarMul_toL2]
    congr 1
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    rw [smoothTensorScalarMul_apply, smoothTensorScalarMul_apply, smul_smul, h x, one_smul]

end RicciFlow.Analysis
