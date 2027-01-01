/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ConnectionForm.Coframe
import RicciFlow.Geometry.LieGroup.Orthogonal.Matrix
import RicciFlow.Analysis.Matrix.FrobeniusColumns
import DifferentialGeometry.Bundle.Hom.Pointwise

/-! # Actual covariant derivatives in orthonormal matrix coordinates

The positive coefficient matrix belongs to the given metric connection. Its
skewness is derived from metric compatibility, and `dA + K A` represents the
actual covariant derivative of the columns of `q⁻¹ A`.
-/

noncomputable section
open Bundle Matrix
open scoped Matrix.Norms.L2Operator Manifold ContDiff
namespace CovariantDerivative
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : E → Type*} [TopologicalSpace (TotalSpace (EuclideanSpace ℝ n) V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle (EuclideanSpace ℝ n) V] [VectorBundle ℝ (EuclideanSpace ℝ n) V]
  [ContMDiffVectorBundle 1 (EuclideanSpace ℝ n) V 𝓘(ℝ, E)]

/-- Matrix of the usual positive connection coefficient in the given coframe. -/
def coframeCoefficientMatrix (cov : CovariantDerivative 𝓘(ℝ, E) (EuclideanSpace ℝ n) V)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (x X : E) : Matrix n n ℝ :=
  Matrix.euclideanCLMEquiv.symm (cov.coframeCoefficients q x X)

/-- Metric compatibility makes the actual positive coefficient matrix skew. -/
theorem coframeCoefficientMatrix_transpose
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 (EuclideanSpace ℝ n) V]
    {cov : CovariantDerivative 𝓘(ℝ, E) (EuclideanSpace ℝ n) V}
    (hcov : cov.IsMetricCompatible)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) {x : E}
    (hq : ∀ w, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, EuclideanSpace ℝ n)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace (EuclideanSpace ℝ n) V)) x)
    (X : E) :
    (cov.coframeCoefficientMatrix q x X)ᵀ = -cov.coframeCoefficientMatrix q x X := by
  have hs := hcov.coframeConnectionForm_mem_skewAdjoint q hq
    ((NormedSpace.fromTangentSpace x).symm X)
  change star (cov.coframeConnectionForm q x ((NormedSpace.fromTangentSpace x).symm X)) =
    -cov.coframeConnectionForm q x ((NormedSpace.fromTangentSpace x).symm X) at hs
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (star (cov.coframeCoefficientMatrix q x X)) = _
  rw [map_star, map_neg]
  change star (Matrix.euclideanCLMEquiv (Matrix.euclideanCLMEquiv.symm
    (cov.coframeCoefficients q x X))) = -Matrix.euclideanCLMEquiv
      (Matrix.euclideanCLMEquiv.symm (cov.coframeCoefficients q x X))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change star (-cov.coframeConnectionForm q x ((NormedSpace.fromTangentSpace x).symm X)) =
    -(-cov.coframeConnectionForm q x ((NormedSpace.fromTangentSpace x).symm X))
  rw [star_neg, hs]

/-- The coordinate expression `dA + K A` is the actual derivative of `q⁻¹ A`.
The matrix field need only be differentiable at the point. -/
theorem coframe_covariantDerivative_matrix
    (cov : CovariantDerivative 𝓘(ℝ, E) (EuclideanSpace ℝ n) V)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) {x : E}
    (hq : ∀ w, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, EuclideanSpace ℝ n)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace (EuclideanSpace ℝ n) V)) x)
    {A : E → Matrix n n ℝ} (hA : DifferentiableAt ℝ A x)
    (X : E) (w : EuclideanSpace ℝ n) :
    q x (cov (fun y => (q y).symm (Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) w)) x
      ((NormedSpace.fromTangentSpace x).symm X)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (fderiv ℝ A x X + cov.coframeCoefficientMatrix q x X * A x) w := by
  let L := (Matrix.euclideanCLMEquiv (n := n)).toContinuousLinearMap
  have hAw : DifferentiableAt ℝ (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) w) x :=
    (L.differentiableAt.comp x hA).clm_apply (differentiableAt_const w)
  have hZ : MDifferentiableAt 𝓘(ℝ, E)
      (𝓘(ℝ, E).prod 𝓘(ℝ, EuclideanSpace ℝ n))
      (fun y => (⟨y, (q y).symm (Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) w)⟩ :
        TotalSpace (EuclideanSpace ℝ n) V)) x :=
    ((ContinuousLinearMap.contMDiffAt_bundle_apply_of_pointwise
      (φ := fun y => (q y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      hq).mdifferentiableAt (by simp)).comp x
        (mdifferentiableAt_id.prodMk hAw.mdifferentiableAt)
  rw [← cov.coframeCoefficients_covariantDerivative q hq hZ X]
  simp only [LinearIsometryEquiv.apply_symm_apply,
    DifferentialGeometry.Geometry.Connection.connectionFormCovDeriv]
  have hd := ((L.hasFDerivAt.comp x hA.hasFDerivAt).clm_apply
    (hasFDerivAt_const w x)).fderiv
  have hd' := congrArg (fun D => D X) hd
  simp only [ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply] at hd'
  change fderiv ℝ (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) w) x X =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (fderiv ℝ A x X) w at hd'
  rw [hd']
  simp only [map_add, map_mul, _root_.add_apply, mul_apply_eq_comp]
  congr 1
  change _ = (Matrix.euclideanCLMEquiv (Matrix.euclideanCLMEquiv.symm
    (cov.coframeCoefficients q x X))) (Matrix.toEuclideanCLM (𝕜 := ℝ) (A x) w)
  rw [ContinuousLinearEquiv.apply_symm_apply]

/-- The full column derivative norm uses the actual fiber metric and agrees
exactly with the Frobenius norm of `dA + K A`. -/
theorem sqrt_sum_norm_covariantDerivative_matrix_eq
    (cov : CovariantDerivative 𝓘(ℝ, E) (EuclideanSpace ℝ n) V)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) {x : E}
    (hq : ∀ w, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, EuclideanSpace ℝ n)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace (EuclideanSpace ℝ n) V)) x)
    {A : E → Matrix n n ℝ} (hA : DifferentiableAt ℝ A x) (X : E) :
    Real.sqrt (∑ k, ‖cov (fun y => (q y).symm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (EuclideanSpace.single k 1))) x
        ((NormedSpace.fromTangentSpace x).symm X)‖ ^ 2) =
      Matrix.frobeniusNorm (fderiv ℝ A x X + cov.coframeCoefficientMatrix q x X * A x) := by
  rw [Matrix.frobeniusNorm_eq_sqrt_sum_norm_columns]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← cov.coframe_covariantDerivative_matrix q hq hA X, (q x).norm_map]

end CovariantDerivative
