/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The pointwise entropy localization identity

For `u = exp (-f)` and `psi = exp (-f / 2) * eta`, expanding the actual metric
energy and the continuous entropy product leaves one explicit divergence.
The cutoff factor may be signed and may vanish. No division by the cutoff,
its logarithm, a PDE, support, or integrability assumption is needed.

The connection is arbitrary in this algebraic identity. The integral consumer
uses the actual Levi-Civita connection. The scalar `c` absorbs the entropy
normalization, and `V` can later be the scalar curvature at the selected point.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gradientFun_exp_neg_half
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    gradientFun g (fun y => Real.exp (-f y / 2)) x =
      (-Real.exp (-f x / 2) / 2) • gradientFun g f x := by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-s / 2))
      (-Real.exp (-f x / 2) / 2) (f x) := by
    convert (((hasDerivAt_id (f x)).neg.div_const 2).exp) using 1 <;>
      simp only [Pi.neg_apply, id_eq]
    ring
  exact (gradientFun_comp g hd.differentiableAt hf).trans (by rw [hd.deriv])

/-- Exact product-gradient energy for an exponential density and an arbitrary signed factor. -/
theorem gradient_energy_exp_neg_half_mul
    (g : SmoothRiemannianMetric I M) {f η : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η x) :
    let ψ : M → ℝ := fun y => Real.exp (-f y / 2) * η y
    4 * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) =
      Real.exp (-f x) * (η x ^ 2 * g.inner x (gradientFun g f x) (gradientFun g f x)
        - 4 * η x * g.inner x (gradientFun g f x) (gradientFun g η x)
        + 4 * g.inner x (gradientFun g η x) (gradientFun g η x)) := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.exp (-f y / 2)) x := by
    have hd : DifferentiableAt ℝ (fun s : ℝ => Real.exp (-s / 2)) (f x) := by
      fun_prop
    exact hd.mdifferentiableAt.comp x hf
  dsimp only
  rw [gradientFun_mul g hd hη, gradientFun_exp_neg_half g hf]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm x (gradientFun g η x) (gradientFun g f x)]
  have he : Real.exp (-f x / 2) ^ 2 = Real.exp (-f x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← he]
  ring



private theorem gradientFun_exp_neg
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    gradientFun g (fun y => Real.exp (-f y)) x =
      (-Real.exp (-f x)) • gradientFun g f x := by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-f x)) (f x) := by
    simpa only [Pi.neg_apply, id_eq, mul_neg, mul_one] using
      ((hasDerivAt_id (f x)).neg.exp)
  exact (gradientFun_comp g hd.differentiableAt hf).trans (by rw [hd.deriv])

/-- Exact divergence of the density times the squared cutoff times the potential gradient. -/
theorem divergence_exp_neg_sq_gradient
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) {f η : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η x)
    (hgrad : MDiffAt (T% fun y => gradientFun g f y) x) :
    divergence cov (fun y => (Real.exp (-f y) * η y ^ 2) • gradientFun g f y) x =
      Real.exp (-f x) * (η x ^ 2 * laplacian cov g f x
        - η x ^ 2 * g.inner x (gradientFun g f x) (gradientFun g f x)
        + 2 * η x * g.inner x (gradientFun g f x) (gradientFun g η x)) := by
  have hu : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Real.exp (-f y)) x := by
    have hd : DifferentiableAt ℝ (fun s : ℝ => Real.exp (-s)) (f x) := by fun_prop
    exact hd.mdifferentiableAt.comp x hf
  have hηsq : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => η y ^ 2) x := by
    have hh := hη.mul hη
    change MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => η y * η y) x at hh
    simpa only [pow_two] using hh
  have heq : gradientFun g (fun y => η y ^ 2) x =
      (2 * η x) • gradientFun g η x := by
    simpa only [pow_two] using gradientFun_mul_self g hη
  change divergence cov ((fun y => Real.exp (-f y) * η y ^ 2) •
    fun y => gradientFun g f y) x = _
  rw [divergence_smul_gradientFun_pair cov g
      (f := fun y => Real.exp (-f y) * η y ^ 2) (hu.mul hηsq) hgrad,
    gradientFun_mul g (f := fun y => Real.exp (-f y)) (h := fun y => η y ^ 2) hu hηsq,
    heq, gradientFun_exp_neg g hf]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [g.symm x (gradientFun g η x) (gradientFun g f x)]
  ring

/-- The entropy integrand is its localized bracket plus gradient and continuous entropy
errors, minus an explicit divergence. All cutoff zeros are included. -/
theorem entropy_density_localization
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) {f η : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hη : MDifferentiableAt I 𝓘(ℝ, ℝ) η x)
    (hgrad : MDiffAt (T% fun y => gradientFun g f y) x) (τ V c : ℝ) :
    let ψ : M → ℝ := fun y => Real.exp (-f y / 2) * η y
    4 * τ * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) +
      τ * V * ψ x ^ 2 + Real.negMulLog (ψ x ^ 2) - c * ψ x ^ 2 =
    Real.exp (-f x) * η x ^ 2 *
      (τ * (2 * laplacian cov g f x -
        g.inner x (gradientFun g f x) (gradientFun g f x) + V) + f x - c) +
      4 * τ * Real.exp (-f x) * g.inner x (gradientFun g η x) (gradientFun g η x) +
      Real.exp (-f x) * Real.negMulLog (η x ^ 2) -
      2 * τ * divergence cov
        (fun y => (Real.exp (-f y) * η y ^ 2) • gradientFun g f y) x := by
  let ψ : M → ℝ := fun y => Real.exp (-f y / 2) * η y
  have hψ : ψ x ^ 2 = Real.exp (-f x) * η x ^ 2 := by
    dsimp only [ψ]
    rw [mul_pow, pow_two, ← Real.exp_add]
    congr 2
    ring
  have he : Real.negMulLog (ψ x ^ 2) =
      Real.exp (-f x) * η x ^ 2 * f x + Real.exp (-f x) * Real.negMulLog (η x ^ 2) := by
    rw [hψ, Real.negMulLog_mul]
    simp only [Real.negMulLog_def, Real.log_exp]
    ring
  have hg := gradient_energy_exp_neg_half_mul g hf hη
  have hd := divergence_exp_neg_sq_gradient cov g hf hη hgrad
  change 4 * τ * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) +
    τ * V * ψ x ^ 2 + Real.negMulLog (ψ x ^ 2) - c * ψ x ^ 2 = _
  rw [he, hψ, hd]
  linear_combination τ * hg




end RicciFlow.Geometry.Operator
