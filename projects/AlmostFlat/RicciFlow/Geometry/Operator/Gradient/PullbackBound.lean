/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Scalar pullback derivative bounded by the actual metric gradient

Only the upper bound on the actual pullback quadratic form is required. No
ambient tangent norm is identified with the supplied Riemannian metric.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A genuine pullback metric bound controls the actual scalar pullback
derivative, with the same squared constant and the actual metric-gradient energy. -/
theorem norm_fderiv_comp_sq_le_of_pullback_metric_bound
    (g : SmoothRiemannianMetric I M) {F : P → M} {f : M → ℝ} {x : P}
    (hF : MDifferentiableAt 𝓘(ℝ, P) I F x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (F x))
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hmetric : ∀ v : P, g.inner (F x) (mfderiv 𝓘(ℝ, P) I F x v)
        (mfderiv 𝓘(ℝ, P) I F x v) ≤ Q * ‖v‖ ^ 2) :
    ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ≤ Q * normGradSqFun g f (F x) := by
  let q := normGradSqFun g f (F x)
  have hq : 0 ≤ q := normGradSqFun_nonneg g f (F x)
  have hchain (v : P) : fderiv ℝ (f ∘ F) x v =
      g.inner (F x) (gradFun g f (F x)) (mfderiv 𝓘(ℝ, P) I F x v) := by
    rw [inner_gradFun]
    simpa only [mfderiv_eq_fderiv] using! mfderiv_comp_apply x hf hF v
  have hpoint (v : P) : ‖fderiv ℝ (f ∘ F) x v‖ ^ 2 ≤ Q * q * ‖v‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs, hchain]
    exact ((g.metric_inner_cauchy_schwarz_sq (F x) (gradFun g f (F x))
      (mfderiv 𝓘(ℝ, P) I F x v)).trans
      (mul_le_mul_of_nonneg_left (hmetric v) hq)).trans_eq (by dsimp [q, normGradSqFun]; ring)
  have hnorm : ‖fderiv ℝ (f ∘ F) x‖ ≤ Real.sqrt (Q * q) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hQ hq)]
    exact hpoint v
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rwa [Real.sq_sqrt (mul_nonneg hQ hq)] at hs

end DifferentialGeometry.Geometry.Operator
