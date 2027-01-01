/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Gaussian drift and its integrating factor

The operator is Df=f'-x f/2. Its square is not the usual
Ornstein-Uhlenbeck generator: it retains the indicated zero-order term.
Conjugating D by exp(x^2/4) gives ordinary differentiation.
-/

noncomputable section
open scoped ContDiff
namespace GaussianCalculus

/-- The first-order Gaussian drift operator, with variance two. -/
def driftDerivative (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f x - x / 2 * f x

/-- The Gaussian integrating factor cancels the first-order drift. -/
theorem driftDerivative_exp_mul
    {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    driftDerivative (fun y => Real.exp (y ^ 2 / 4) * f y) x =
      Real.exp (x ^ 2 / 4) * deriv f x := by
  have he := (((hasDerivAt_id x).pow 2).div_const 4).exp
  have hd := he.mul hf.hasDerivAt
  have hd' : HasDerivAt (fun y => Real.exp (y ^ 2 / 4) * f y)
      (Real.exp (x ^ 2 / 4) * (2 * x / 4) * f x +
        Real.exp (x ^ 2 / 4) * deriv f x) x := by
    convert! hd using 1
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one]
  rw [driftDerivative, hd'.deriv]
  ring

/-- The integrating-factor identity as an equality of functions. -/
theorem driftDerivative_exp_mul_eq
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    driftDerivative (fun y => Real.exp (y ^ 2 / 4) * f y) =
      fun x => Real.exp (x ^ 2 / 4) * deriv f x := by
  funext x
  exact driftDerivative_exp_mul (hf x)

/-- Applying the drift twice retains only the second derivative of the unweighted function. -/
theorem driftDerivative_twice_exp_mul
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    driftDerivative (driftDerivative (fun y => Real.exp (y ^ 2 / 4) * f y)) x =
      Real.exp (x ^ 2 / 4) * deriv (deriv f) x := by
  rw [driftDerivative_exp_mul_eq (hf.differentiable (by simp))]
  exact driftDerivative_exp_mul
    ((hf.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from by simp)).differentiable_deriv_two x)
end GaussianCalculus
noncomputable section
namespace GaussianCalculus
/-- The sum of the two squared Gaussian drift operators on the plane. -/
def planeSecondSum (w : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  driftDerivative (driftDerivative (fun x => w (x, z.2))) z.1 +
    driftDerivative (driftDerivative (fun y => w (z.1, y))) z.2
end GaussianCalculus


