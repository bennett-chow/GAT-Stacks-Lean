/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Actual bounded Fourier modes of the Gaussian line kernel -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace RicciFlow.VolumeDichotomy

/-- The bounded real Fourier mode of the actual Gaussian probability. -/
theorem integral_cos_gaussianReal (μ k : ℝ) (v : ℝ≥0) :
    (∫ x, Real.cos (k*x) ∂gaussianReal μ v) =
      Real.exp (-(v:ℝ)*k^2/2) * Real.cos (k*μ) := by
  have hi : Integrable (fun x : ℝ => Complex.exp ((k*x:ℝ)*Complex.I))
      (gaussianReal μ v) := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [] with x
    rw [Complex.norm_exp_ofReal_mul_I]
  simp only [Complex.ofReal_mul] at hi
  have hc := congrArg Complex.re (charFun_gaussianReal (μ := μ) (v := v) k)
  rw [charFun_apply_real] at hc
  have hri : (∫ x : ℝ, (Complex.exp ((k:ℂ)*x*Complex.I)).re ∂gaussianReal μ v) =
      (∫ x : ℝ, Complex.exp ((k:ℂ)*x*Complex.I) ∂gaussianReal μ v).re :=
    integral_re hi
  calc
    (∫ x, Real.cos (k*x) ∂gaussianReal μ v) =
        (∫ x : ℝ, (Complex.exp ((k:ℂ)*x*Complex.I)).re ∂gaussianReal μ v) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    _ = (Complex.exp ((k:ℂ)*μ*Complex.I-(v:ℝ)*k^2/2)).re := hri.trans hc
    _ = Real.exp (-(v:ℝ)*k^2/2) * Real.cos (k*μ) := by
      simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,pow_two,neg_div]

/-- The same formula at an arbitrary phase center. -/
theorem integral_cos_sub_gaussianReal (μ k a : ℝ) (v : ℝ≥0) :
    (∫ x, Real.cos (k*(x-a)) ∂gaussianReal μ v) =
      Real.exp (-(v:ℝ)*k^2/2) * Real.cos (k*(μ-a)) := by
  have h := integral_cos_gaussianReal (μ-a) k v
  rw [← gaussianReal_map_sub_const (μ := μ) (v := v) a,
    integral_map (by fun_prop) (by fun_prop)] at h
  exact h
end RicciFlow.VolumeDichotomy
