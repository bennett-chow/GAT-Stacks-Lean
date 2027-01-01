/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundDensityBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ModelEntropy

/-! # Recovery of the four-dimensional physical Nash entropy from a round slice coefficient -/
noncomputable section
open Real DifferentialGeometry.PDE.RicciFlow.Entropy
namespace BryantBlueprint.SphericalEnd

/-- The Gaussian coefficient and the intrinsic area fix W independently of backward
time. The area of the radius-two three-sphere at backward time one is sixteen π². -/
theorem entropy_of_round_coefficient {τ W : ℝ} (hτ : 0 < τ)
    (hn : roundDensityCeiling W (-τ) * √(4 * π * τ) *
      (√(4 * τ) ^ 3 * (2 * π ^ 2)) = 1) :
    W = log 2 + log π / 2 - 3 / 2 := by
  let a := 4*π*τ
  have ha : 0 < a := mul_pos (mul_pos (by norm_num) pi_pos) hτ
  have ht : 0 < 4*τ := by positivity
  have hpre : perelmanDensityPrefactor 4 τ = (a ^ 2)⁻¹ := by
    change a ^ (-((4 : ℕ) : ℝ) / 2) = _
    rw [show (-((4 : ℕ) : ℝ) / 2) = -(2 : ℝ) by norm_num,rpow_neg ha.le]
    norm_num
  change perelmanDensityPrefactor 4 (- -τ) * exp (-(W + 3 / 2)) * _ * _ = 1 at hn
  rw [neg_neg,hpre] at hn
  have hlog := congrArg log hn
  change log (((a ^ 2)⁻¹ * exp (-(W + 3 / 2))) * √a * (√(4*τ)^3 * (2*π^2))) = log 1 at hlog
  have hleft : log ((a^2)⁻¹ * exp (-(W+3/2)) * √a) =
      -(2*log a) - (W+3/2) + log a/2 := by
    rw [log_mul (by positivity) (sqrt_pos.mpr ha).ne',
      log_mul (inv_ne_zero (pow_ne_zero 2 ha.ne')) (exp_ne_zero _),
      log_inv,log_pow,log_exp,log_sqrt ha.le]
    push_cast
    ring
  have hright : log (√(4*τ)^3 * (2*π^2)) =
      3*(log (4*τ)/2) + (log 2 + 2*log π) := by
    rw [log_mul (by positivity) (by positivity),log_pow,
      log_sqrt ht.le,log_mul (by norm_num) (pow_ne_zero _ pi_pos.ne'),log_pow]
    norm_num
  rw [log_mul (by positivity) (by positivity),hleft,hright,log_one] at hlog
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  dsimp only [a] at hlog
  rw [log_mul (by positivity) hτ.ne',log_mul (by norm_num) pi_pos.ne',
    log_mul (by norm_num) hτ.ne',h4] at hlog
  linarith

end BryantBlueprint.SphericalEnd
