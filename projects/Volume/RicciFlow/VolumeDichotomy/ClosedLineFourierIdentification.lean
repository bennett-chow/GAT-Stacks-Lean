/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.GaussianLineFourier
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-! # Identifying the line law by real Fourier modes -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Topology BoundedContinuousFunction
namespace RicciFlow.VolumeDichotomy

/-- Translated cosine tests determine a finite real-line measure, including
its total mass at frequency zero. -/
theorem closedLine_measure_eq_of_cos_tests
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ k a : ℝ, (∫ x, Real.cos (k*x-a) ∂μ) = ∫ x, Real.cos (k*x-a) ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFun
  funext k
  let F := fun x : ℝ => Complex.exp ((k*x : ℝ)*Complex.I)
  have hi (σ : Measure ℝ) [IsFiniteMeasure σ] : Integrable F σ := by
    apply Integrable.of_bound (by dsimp only [F]; fun_prop) 1
    exact Filter.Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le
  rw [charFun_apply_real, charFun_apply_real]
  simp only [← Complex.ofReal_mul]
  change (∫ x, F x ∂μ) = ∫ x, F x ∂ν
  apply Complex.ext
  · change (RCLike.re : ℂ → ℝ) (∫ x, F x ∂μ) = (RCLike.re : ℂ → ℝ) (∫ x, F x ∂ν)
    rw [← integral_re (hi μ), ← integral_re (hi ν)]
    simpa [F, Complex.exp_re, Complex.mul_re, Complex.mul_im] using h k 0
  · change (RCLike.im : ℂ → ℝ) (∫ x, F x ∂μ) = (RCLike.im : ℂ → ℝ) (∫ x, F x ∂ν)
    rw [← integral_im (hi μ), ← integral_im (hi ν)]
    simpa [F, Complex.exp_im, Complex.mul_re, Complex.mul_im, Real.cos_sub_pi_div_two] using
      h k (Real.pi/2)

end RicciFlow.VolumeDichotomy
