/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-!
# Exponential information and directional gradient bounds
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The information of an exponential is its value times the original gradient square. -/
theorem gradient_exp_information (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (ℓ : ℝ) :
    g.inner x (gradientFun g (fun y => Real.exp (ℓ * f y)) x)
      (gradientFun g (fun y => Real.exp (ℓ * f y)) x) / Real.exp (ℓ * f x) =
        ℓ ^ 2 * Real.exp (ℓ * f x) * g.inner x (gradientFun g f x) (gradientFun g f x) := by
  have hd : HasDerivAt (fun z : ℝ => Real.exp (ℓ * z)) (Real.exp (ℓ * f x) * ℓ) (f x) := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (f x)).const_mul ℓ).exp
  rw [gradientFun_comp g hd.differentiableAt hf, hd.deriv]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp [(Real.exp_pos (ℓ * f x)).ne']

/-- A directional differential bound controls the actual metric gradient square. -/
theorem gradient_sq_le_of_directional_bound (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) {L : ℝ}
    (hd : ∀ v : TangentSpace I x,
      |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)| ≤ L * Real.sqrt (g.inner x v v)) :
    g.inner x (gradientFun g f x) (gradientFun g f x) ≤ L ^ 2 := by
  have hn := metric_inner_self_nonneg g x (gradientFun g f x)
  have h := hd (gradientFun g f x)
  change |mvfderiv (I := I) f x (gradientFun g f x)| ≤ _ at h
  rw [← inner_gradientFun] at h
  rw [abs_of_nonneg hn] at h
  have hs := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg (g.inner x (gradientFun g f x) (gradientFun g f x))
  nlinarith [sq_nonneg (Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) - L)]
end DifferentialGeometry.Geometry.Operator
