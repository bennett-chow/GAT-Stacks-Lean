/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ConnectionForm.CoframeMatrix

/-! # Actual matrix connection coefficients on manifold bases

The coefficient is minus the pinned coframe form. The coordinate identity
uses actual vector-valued manifold differentials and actual tangent vectors;
all norms remain those of the given metric bundle.
-/

noncomputable section
open Bundle Matrix
open scoped Matrix.Norms.L2Operator Manifold ContDiff
namespace CovariantDerivative
variable {n E : Type*} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : M → Type*} [TopologicalSpace (TotalSpace (EuclideanSpace ℝ n) V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle (EuclideanSpace ℝ n) V] [VectorBundle ℝ (EuclideanSpace ℝ n) V]
  [ContMDiffVectorBundle 1 (EuclideanSpace ℝ n) V I]

/-- Matrix of the usual positive coefficient on an actual manifold tangent vector. -/
def manifoldCoframeCoefficientMatrix (cov : CovariantDerivative I (EuclideanSpace ℝ n) V)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) (x : M) (X : TangentSpace I x) :
    Matrix n n ℝ :=
  Matrix.euclideanCLMEquiv.symm (-cov.coframeConnectionForm q x X)

/-- Metric compatibility makes the actual tangent-direction coefficient skew. -/
theorem manifoldCoframeCoefficientMatrix_transpose
    [IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ n) V]
    {cov : CovariantDerivative I (EuclideanSpace ℝ n) V} (hcov : cov.IsMetricCompatible)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) {x : M}
    (hq : ∀ w, ContMDiffAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace (EuclideanSpace ℝ n) V)) x)
    (X : TangentSpace I x) :
    (cov.manifoldCoframeCoefficientMatrix q x X)ᵀ =
      -cov.manifoldCoframeCoefficientMatrix q x X := by
  have hs := hcov.coframeConnectionForm_mem_skewAdjoint q hq X
  change star (cov.coframeConnectionForm q x X) = -cov.coframeConnectionForm q x X at hs
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ)).injective
  change Matrix.toEuclideanCLM (𝕜 := ℝ)
    (star (cov.manifoldCoframeCoefficientMatrix q x X)) = _
  rw [map_star, map_neg]
  change star (Matrix.euclideanCLMEquiv (Matrix.euclideanCLMEquiv.symm
    (-cov.coframeConnectionForm q x X))) = -Matrix.euclideanCLMEquiv
      (Matrix.euclideanCLMEquiv.symm (-cov.coframeConnectionForm q x X))
  rw [ContinuousLinearEquiv.apply_symm_apply, star_neg, hs]

/-- The actual manifold covariant derivative has coordinate expression `dA + K A`. -/
theorem coframe_covariantDerivative_manifoldMatrix
    (cov : CovariantDerivative I (EuclideanSpace ℝ n) V)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) {x : M}
    (hq : ∀ w, ContMDiffAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace (EuclideanSpace ℝ n) V)) x)
    {A : M → Matrix n n ℝ} (hA : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) A x)
    (X : TangentSpace I x) (w : EuclideanSpace ℝ n) :
    q x (cov (fun y => (q y).symm (Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) w)) x X) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (mvfderiv I A x X + cov.manifoldCoframeCoefficientMatrix q x X * A x) w := by
  let L := (Matrix.euclideanCLMEquiv (n := n)).toContinuousLinearMap
  have hLA : MDifferentiableAt I
      𝓘(ℝ, EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) (L ∘ A) x :=
    L.differentiableAt.comp_mdifferentiableAt hA
  have hAw : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ n)
      (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) w) x :=
    hLA.clm_apply mdifferentiableAt_const
  have hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n))
      (fun y => (⟨y, (q y).symm (Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) w)⟩ :
        TotalSpace (EuclideanSpace ℝ n) V)) x :=
    ((ContinuousLinearMap.contMDiffAt_bundle_apply_of_pointwise
      (φ := fun y => (q y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
      hq).mdifferentiableAt (by simp)).comp x (mdifferentiableAt_id.prodMk hAw)
  rw [cov.coframe_covariantDerivative q hq hZ]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  have hd := congrArg (fun D => D X)
    (hLA.mvfderiv_clm_apply (mdifferentiableAt_const (c := w)))
  rw [mvfderiv_comp x L.differentiableAt.mdifferentiableAt hA,
    mvfderiv_eq_fderiv, L.fderiv] at hd
  simp only [mvfderiv_const, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hd
  change mvfderiv I (fun y => Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) w) x X =
    Matrix.toEuclideanCLM (𝕜 := ℝ) (mvfderiv I A x X) w at hd
  rw [hd]
  simp only [map_add, map_mul, _root_.add_apply, mul_apply_eq_comp]
  have he : Matrix.toEuclideanCLM (𝕜 := ℝ)
      (cov.manifoldCoframeCoefficientMatrix q x X) = -cov.coframeConnectionForm q x X := by
    change Matrix.euclideanCLMEquiv (Matrix.euclideanCLMEquiv.symm
      (-cov.coframeConnectionForm q x X)) = _
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  rw [he]
  simp only [_root_.neg_apply, sub_eq_add_neg]

/-- The exact full-column derivative norm on a manifold is the Frobenius norm
of the actual coordinate expression, with no ambient tangent norm substitution. -/
theorem sqrt_sum_norm_covariantDerivative_manifoldMatrix_eq
    (cov : CovariantDerivative I (EuclideanSpace ℝ n) V)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] EuclideanSpace ℝ n) {x : M}
    (hq : ∀ w, ContMDiffAt I (I.prod 𝓘(ℝ, EuclideanSpace ℝ n)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace (EuclideanSpace ℝ n) V)) x)
    {A : M → Matrix n n ℝ} (hA : MDifferentiableAt I 𝓘(ℝ, Matrix n n ℝ) A x)
    (X : TangentSpace I x) :
    Real.sqrt (∑ k, ‖cov (fun y => (q y).symm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A y) (EuclideanSpace.single k 1))) x X‖ ^ 2) =
      Matrix.frobeniusNorm
        (mvfderiv I A x X + cov.manifoldCoframeCoefficientMatrix q x X * A x) := by
  rw [Matrix.frobeniusNorm_eq_sqrt_sum_norm_columns]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [← cov.coframe_covariantDerivative_manifoldMatrix q hq hA X, (q x).norm_map]

end CovariantDerivative
