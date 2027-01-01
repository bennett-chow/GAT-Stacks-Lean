/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The scalar Laplacian of a natural power

The chain rule is stated for any covariant derivative and the actual metric
gradient. Natural-number subtraction keeps the zero and linear cases total.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The scalar Laplacian chain rule for a natural power, including powers
zero and one. Twice continuously differentiable data suffice. -/
theorem laplacian_pow (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (n : ℕ) (x : M) :
    laplacian cov g (fun y => f y ^ n) x =
      (n : ℝ) * f x ^ (n - 1) * laplacian cov g f x +
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * f x ^ (n - 2) *
          g.inner x (gradientFun g f x) (gradientFun g f x) := by
  have hd : deriv (fun z : ℝ => z ^ n) = fun z => (n : ℝ) * z ^ (n - 1) :=
    funext fun z => deriv_pow_field n
  have hdd (z : ℝ) : HasDerivAt (deriv (fun w : ℝ => w ^ n))
      ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * z ^ (n - 2)) z := by
    rw [hd]
    convert (hasDerivAt_pow (n - 1) z).const_mul (n : ℝ) using 1
    rw [Nat.sub_sub]
    ring
  have h := laplacian_comp cov g (φ := fun z : ℝ => z ^ n)
    (fun z => (hasDerivAt_pow n z).differentiableAt)
    (hdd (f x)).differentiableAt
    (fun y => hf.mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt_one g (hf x)).mdifferentiableAt (by norm_num))
  rw [deriv_pow_field, (hdd (f x)).deriv] at h
  exact h
end RicciFlow.Geometry.Operator
