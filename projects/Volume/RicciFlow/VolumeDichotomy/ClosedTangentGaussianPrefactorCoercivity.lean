/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianBootstrapAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

/-! # Sublinear prefactor coercivity for the entropy-scaled pair Gaussian

This arithmetic step combines the actual level-set separation estimate with
the two actual column moments. It does not assume a Gaussian conclusion.
-/
namespace RicciFlow.VolumeDichotomy

/-- Logarithmic prefactor improvement with the physical three-distance triangle.
The two inequalities are respectively the localized separation bound and the
prior Gaussian integrated against the same two heat columns. -/
theorem gaussian_pair_log_prefactor_coercivity
    {d c u v θ Q E A Z L C : ℝ}
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 4) (hQ : 0 < Q)
    (hQθ : Q * θ ≤ 1 / 4) (htriangle : d ≤ u + v + c)
    (hseparation : Real.log A ≤ Real.log (8 * L) - c ^ 2 / (16 * (1 - θ)))
    (hmoment : Real.log A + (u ^ 2 + v ^ 2) / (Q * θ) ≤
      2 * Real.log Z + C + 20 * E * d) :
    5 * (Real.log A + d ^ 2 / 64) ≤
      2 * Real.log Z + 4 * Real.log (8 * L) + C + 5120 * E ^ 2 := by
  have hcoerc := coarse_gaussian_three_distance_exponent_le hd hc hu hv
    (show (0 : ℝ) ≤ 0 from le_rfl) hθ hθ₁ hQ hQθ
    (by simpa only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] using htriangle)
    (L := 5 * E)
  have hdivision : (u ^ 2 + v ^ 2) / (4 * Q * θ) =
      (u ^ 2 + v ^ 2) / (Q * θ) / 4 := by ring
  rw [hdivision] at hcoerc
  linear_combination 4 * hseparation + hmoment + 4 * hcoerc

/-- Once the sublinear logarithmic estimate is available, the prefactor can be
halved above an explicit geometry-independent threshold. -/
theorem gaussian_pair_prefactor_halving_of_log_coercivity
    {A Z C d : ℝ} (hA : 0 < A) (hZ : 1 ≤ Z)
    (hthreshold : 32 * Real.exp C < Z)
    (hcoercivity : 5 * (Real.log A + d ^ 2 / 64) ≤ 2 * Real.log Z + C) :
    A ≤ (Z / 2) * Real.exp (-d ^ 2 / 64) := by
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ
  have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hthresholdlog := Real.log_lt_log (by positivity : 0 < 32 * Real.exp C) hthreshold
  rw [Real.log_mul (by norm_num : (32 : ℝ) ≠ 0) (Real.exp_ne_zero C),
    Real.log_exp] at hthresholdlog
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    have hh := Real.log_pow (2 : ℝ) 5
    norm_num only [show (2 : ℝ) ^ 5 = 32 by norm_num] at hh
    exact hh
  rw [hlog32] at hthresholdlog
  have hlogbound : Real.log A ≤ Real.log (Z / 2) - d ^ 2 / 64 := by
    rw [Real.log_div hZpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hh := Real.exp_le_exp.mpr hlogbound
  rw [Real.exp_log hA, Real.exp_sub, Real.exp_log (div_pos hZpos (by norm_num))] at hh
  have he : Real.exp (-d ^ 2 / 64) = (Real.exp (d ^ 2 / 64))⁻¹ := by
    rw [neg_div, Real.exp_neg]
  rw [he]
  simpa only [div_eq_mul_inv] using hh

end RicciFlow.VolumeDichotomy
