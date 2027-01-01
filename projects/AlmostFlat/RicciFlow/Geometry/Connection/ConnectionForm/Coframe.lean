/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.OrthonormalFrame
import DifferentialGeometry.Geometry.Connection.ConnectionForm.Curvature

/-! # Connection coefficients in an actual orthonormal coframe

Over a vector-space base, convert the pinned coframe connection form to the
usual positive connection coefficients: `q (D Z) = d(q Z) + A (q Z)`.
The minus sign below is essential: the pinned coframe form uses the opposite
sign. These coefficients retain the given connection and the actual fiber metric.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : E → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]

/-- The usual positive connection coefficient field of an orthonormal coframe. -/
def coframeCoefficients (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F) (x : E) : E →L[ℝ] F →L[ℝ] F :=
  -((cov.coframeConnectionForm (IP := 𝓘(ℝ, E)) q x).comp
    (NormedSpace.fromTangentSpace x).symm.toContinuousLinearMap)

/-- Actual covariant differentiation is represented by the usual coefficient
operator, with the same section, connection, and coframe. -/
theorem coframeCoefficients_covariantDerivative
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F) {x : E}
    (hq : ∀ w, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    {Z : ∀ y, V y}
    (hZ : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
      (fun y => (⟨y, Z y⟩ : TotalSpace F V)) x) (X : E) :
    connectionFormCovDeriv (cov.coframeCoefficients q) (fun y => q y (Z y)) X x =
      q x (cov Z x ((NormedSpace.fromTangentSpace x).symm X)) := by
  rw [cov.coframe_covariantDerivative q hq hZ, mvfderiv_eq_fderiv]
  simp [connectionFormCovDeriv, coframeCoefficients, sub_eq_add_neg]

/-- The positive coefficient applied to a constant model vector is the actual
covariant derivative of the corresponding frame section. -/
theorem coframeCoefficients_apply
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F) {x : E}
    (hq : ∀ w, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x) (X : E) (w : F) :
    cov.coframeCoefficients q x X w =
      q x (cov (fun y => (q y).symm w) x ((NormedSpace.fromTangentSpace x).symm X)) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply, connectionFormCovDeriv,
    fderiv_const_apply, zero_apply, zero_add] using
      cov.coframeCoefficients_covariantDerivative q hq
        ((hq w).mdifferentiableAt (by simp)) X

/-- An actual frame derivative bound controls the coefficient operator norm. -/
theorem norm_coframeCoefficients_le_of_covariantDerivative_bound
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F) {x : E}
    (hq : ∀ w, ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ X : E, ∀ w : F,
      ‖cov (fun y => (q y).symm w) x ((NormedSpace.fromTangentSpace x).symm X)‖ ≤
        C * ‖X‖ * ‖w‖) :
    ‖cov.coframeCoefficients q x‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro X
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg X))
  intro w
  rw [cov.coframeCoefficients_apply q hq, (q x).norm_map]
  exact hbound X w

variable [FiniteDimensional ℝ E] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F V]

/-- Smoothness of the actual coefficient field, not a caller-supplied
regularity assumption on a separate matrix field. -/
theorem contDiff_coframeCoefficients
    (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    (hcov : ContMDiffCovariantDerivative cov ∞)
    (q : ∀ x, V x ≃ₗᵢ[ℝ] F)
    (hq : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V))) :
    ContDiff ℝ ∞ (cov.coframeCoefficients q) := by
  apply ContMDiff.contDiff
  intro x
  apply contMDiffAt_clm_of_pointwise
  intro X
  have hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, (NormedSpace.fromTangentSpace x).symm X⟩ :
        TangentBundle 𝓘(ℝ, E) E)) := by
    apply (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr
    exact contDiff_const
  exact (((cov.contMDiff_coframeConnectionForm hcov q hq).comp hX).neg) x

end CovariantDerivative
