/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SecondAxisLimit
import RicciFlow.Analysis.Elliptic.LeviContact

/-! # Contracting the Levi matrix with a complex direction

The entries use the order i, conjugate j. In the quadratic form with
the conjugate vector on the left the real directions therefore use
the conjugate coordinates.
-/

open Matrix
open scoped ContDiff

namespace Real

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {a b : ι → E}

/-- The antisymmetric imaginary term makes the chart matrix Hermitian. -/
theorem chartLevi_isHermitian (f : E → ℝ) (a b : ι → E) :
    (chartLevi f a b).IsHermitian := by
  ext i j
  simp [chartLevi, axisHessian_comm f (a j) (a i), axisHessian_comm f (b j) (b i),
    axisHessian_comm f (a j) (b i), axisHessian_comm f (b j) (a i)]
  ring

variable [Fintype ι]

private theorem hessian_sum (hf : ContDiffAt ℝ ∞ f 0) (u : ι → E) :
    axisHessian f (∑ i, u i) (∑ i, u i) = ∑ i, ∑ j, axisHessian f (u i) (u j) := by
  simp only [axisHessian, axisDerivative_eq_second hf, map_sum, _root_.sum_apply,
    ← Finset.sum_div, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => fderiv ℝ (fderiv ℝ f) 0 (u j) (u i))]

omit [Fintype ι] in
private theorem entry (hf : ContDiffAt ℝ ∞ f 0) (a b : ι → E) (w : ι → ℂ) (i j : ι) :
    (star (w i) * (chartLevi f a b i j * w j)).re =
      (axisHessian f ((w i).re • a i - (w i).im • b i) ((w j).re • a j - (w j).im • b j) +
        axisHessian f ((w i).im • a i + (w i).re • b i)
          ((w j).im • a j + (w j).re • b j)) / 4 := by
  simp [chartLevi, axisHessian, axisDerivative_eq_second hf, map_smul]
  ring

/-- The two real second derivatives behind a Hermitian matrix test.
No orthogonality or linear independence of the coordinate axes is needed. -/
theorem chartLevi_quadratic (hf : ContDiffAt ℝ ∞ f 0) (a b : ι → E) (w : ι → ℂ) :
    let p := ∑ i, ((w i).re • a i - (w i).im • b i)
    let q := ∑ i, ((w i).im • a i + (w i).re • b i)
    star w ⬝ᵥ chartLevi f a b *ᵥ w =
      ((axisHessian f p p + axisHessian f q q) / 4 : ℝ) := by
  dsimp only
  apply Complex.ext
  · simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum,
      entry hf, hessian_sum hf, Complex.ofReal_re]
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
  · rw [Complex.ofReal_im]
    exact (chartLevi_isHermitian f a b).im_star_dotProduct_mulVec_self w

end Real
