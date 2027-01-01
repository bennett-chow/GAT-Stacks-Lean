/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.PotentialCutoffEnergy

/-! # Actual chart derivatives from the intrinsic gradient

The derivative chain rule and metric Cauchy--Schwarz turn an upper bound for
the chart's pullback metric into the operator-norm bound needed by Euclidean
Morrey. No bound for the pulled-back gradient is assumed.
-/
set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Manifold
variable {V E H N : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- An upper chart-metric bound gives the actual directional derivative
estimate for the composition with that same chart. -/
theorem fderiv_comp_sq_le_of_chart_metric_upper
    (g : SmoothRiemannianMetric I N) {ψ : V → N} {u : N → ℝ} {z : V}
    (hψ : MDifferentiableAt 𝓘(ℝ, V) I ψ z)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u (ψ z)) {C : ℝ}
    (hmetric : ∀ v : V, g.inner (ψ z)
      (mfderiv 𝓘(ℝ, V) I ψ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
      (mfderiv 𝓘(ℝ, V) I ψ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) ≤ C * ‖v‖ ^ 2)
    (v : V) :
    (fderiv ℝ (u ∘ ψ) z v) ^ 2 ≤ C * normGradSqFun g u (ψ z) * ‖v‖ ^ 2 := by
  have hchain : fderiv ℝ (u ∘ ψ) z v =
      g.inner (ψ z) (gradientFun g u (ψ z))
        (mfderiv 𝓘(ℝ, V) I ψ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) := by
    have hc := mvfderiv_comp_apply z hu hψ
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
    rw [mvfderiv_eq_fderiv] at hc
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [← inner_gradientFun] at hc
    exact hc
  rw [hchain]
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g (ψ z)
    (gradientFun g u (ψ z))
    (mfderiv 𝓘(ℝ, V) I ψ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
  have hm := mul_le_mul_of_nonneg_left (hmetric v)
    (metric_inner_self_nonneg g (ψ z) (gradientFun g u (ψ z)))
  change _ ≤ C * g.inner (ψ z) (gradientFun g u (ψ z))
    (gradientFun g u (ψ z)) * ‖v‖ ^ 2
  exact hcs.trans (by simpa only [mul_assoc, mul_comm C] using hm)

/-- The actual Euclidean derivative operator norm is controlled by the
intrinsic gradient and the upper pullback-metric bound. -/
theorem norm_fderiv_comp_sq_le_of_chart_metric_upper
    (g : SmoothRiemannianMetric I N) {ψ : V → N} {u : N → ℝ} {z : V}
    (hψ : MDifferentiableAt 𝓘(ℝ, V) I ψ z)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u (ψ z)) {C : ℝ} (hC : 0 ≤ C)
    (hmetric : ∀ v : V, g.inner (ψ z)
      (mfderiv 𝓘(ℝ, V) I ψ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))
      (mfderiv 𝓘(ℝ, V) I ψ z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) ≤ C * ‖v‖ ^ 2) :
    ‖fderiv ℝ (u ∘ ψ) z‖ ^ 2 ≤ C * normGradSqFun g u (ψ z) := by
  have hq : 0 ≤ normGradSqFun g u (ψ z) := metric_inner_self_nonneg g (ψ z) _
  have hprod := mul_nonneg hC hq
  have hop : ‖fderiv ℝ (u ∘ ψ) z‖ ≤ Real.sqrt (C * normGradSqFun g u (ψ z)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))).mp
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hprod, mul_assoc] using
      fderiv_comp_sq_le_of_chart_metric_upper g hψ hu hmetric v
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hop).trans_eq
    (Real.sq_sqrt hprod)

end RicciFlow.Analysis.Manifold
