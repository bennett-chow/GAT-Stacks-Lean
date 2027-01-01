/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.Centers
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Numerical constants for the entropy-normalized kernel bootstrap

These are the internal numerical choices in the reviewed proof of Bamler's
Theorem 7.1 (arXiv:2008.07093v3). They depend only on the natural dimension
`n` and the nonnegative dimensionless scalar parameter `κ`. Their definitions
precede all geometric data. `kernelBound` is a candidate final coefficient;
this module proves its numerical properties, not a heat-kernel estimate.

The four candidates defining `timeScale` enforce the time separation, tail
exponent, entropy comparison, and local oscillation estimates simultaneously.
The polynomial scalar variant of the source theorem is a separate obligation.
-/

set_option autoImplicit false

noncomputable section

open Set
open RicciFlow.Bamler.Variance

namespace RicciFlow.Bamler.HeatKernelBootstrap

/-- The dimensionless bound for the squared spatial Nash gradient. -/
def entropyRate (n : ℕ) (κ : ℝ) : ℝ := 2 * (n : ℝ) / 3 + κ

/-- The coefficient in the physical-scale kernel gradient bound. -/
def gradientFactor (n : ℕ) (κ : ℝ) : ℝ :=
  (2 : ℝ) ^ (((n : ℝ) + 1) / 2) * Real.exp ((n : ℝ) + κ)

/-- The dimensional center-ball enlargement giving a tail factor of `1/8`. -/
def tailScale (n : ℕ) : ℝ := (16 * (4 / 3 : ℝ) ^ ((n : ℝ) / 2)) ^ 2

/-- The time-scale choice, positive for `n > 0` and `κ ≥ 0`, satisfying the
four bootstrap restrictions on that domain. -/
def timeScale (n : ℕ) (κ : ℝ) : ℝ :=
  min (min (1 / 2)
    (Real.sqrt (Real.log 2 / (2 * entropyRate n κ))))
    (min (Real.log 2 /
      (Real.sqrt (entropyRate n κ * Hn n) * (1 + Real.sqrt (tailScale n))))
      (1 / (16 * gradientFactor n κ * Real.sqrt (tailScale n * Hn n))))

/-- The dimensional lower coefficient for the center-ball volume. -/
def volumeFactor (n : ℕ) (κ : ℝ) : ℝ :=
  (1 - 1 / tailScale n) * (4 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2) *
    Real.exp (-Real.sqrt (((n : ℝ) + κ) / (tailScale n - 1)))

/-- The candidate coefficient after affine supremum absorption, positive
for `n > 0` and `κ ≥ 0`. -/
def kernelBound (n : ℕ) (κ : ℝ) : ℝ :=
  2 * Real.exp κ / (volumeFactor n κ * timeScale n κ ^ n)

theorem entropyRate_pos {n : ℕ} {κ : ℝ} (hn : 0 < n) (hκ : 0 ≤ κ) :
    0 < entropyRate n κ := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold entropyRate
  positivity

theorem gradientFactor_pos (n : ℕ) (κ : ℝ) : 0 < gradientFactor n κ := by
  unfold gradientFactor
  positivity

theorem one_lt_tailScale (n : ℕ) : 1 < tailScale n := by
  have hp : 1 ≤ (4 / 3 : ℝ) ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  unfold tailScale
  nlinarith [sq_nonneg (16 * (4 / 3 : ℝ) ^ ((n : ℝ) / 2) - 1)]

theorem tailScale_pos (n : ℕ) : 0 < tailScale n :=
  zero_lt_one.trans (one_lt_tailScale n)

theorem sqrt_tailScale (n : ℕ) :
    Real.sqrt (tailScale n) = 16 * (4 / 3 : ℝ) ^ ((n : ℝ) / 2) := by
  unfold tailScale
  exact Real.sqrt_sq (by positivity)

/-- The exact tail contraction in the reciprocal-square-root form. -/
theorem tail_ratio (n : ℕ) :
    2 * (4 / 3 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (tailScale n) = 1 / 8 := by
  rw [sqrt_tailScale]
  have hp : (4 / 3 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  field_simp [hp]
  ring

/-- The same tail contraction in the actual center-complement API's form. -/
theorem tail_decay (n : ℕ) :
    2 * (4 / 3 : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt ((tailScale n)⁻¹) = 1 / 8 := by
  rw [Real.sqrt_inv, ← div_eq_mul_inv]
  exact tail_ratio n

theorem timeScale_pos {n : ℕ} {κ : ℝ} (hn : 0 < n) (hκ : 0 ≤ κ) :
    0 < timeScale n κ := by
  have hb := entropyRate_pos hn hκ
  have hg := gradientFactor_pos n κ
  have ha := tailScale_pos n
  have hh := Hn_pos n
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold timeScale
  positivity

theorem timeScale_le_half (n : ℕ) (κ : ℝ) : timeScale n κ ≤ 1 / 2 :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem timeScale_sq_le_quarter {n : ℕ} {κ : ℝ} (hn : 0 < n) (hκ : 0 ≤ κ) :
    timeScale n κ ^ 2 ≤ 1 / 4 := by
  have h := (sq_le_sq₀ (timeScale_pos hn hκ).le
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr (timeScale_le_half n κ)
  rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h
  exact h

/-- The second scale restriction bounds the exponent in the tail estimate. -/
theorem timeScale_tail_exponent_le {n : ℕ} {κ : ℝ} (hn : 0 < n) (hκ : 0 ≤ κ) :
    2 * timeScale n κ ^ 2 * entropyRate n κ ≤ Real.log 2 := by
  have hb := entropyRate_pos hn hκ
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < 2 * entropyRate n κ := mul_pos (by norm_num) hb
  have hmin : timeScale n κ ≤ Real.sqrt (Real.log 2 / (2 * entropyRate n κ)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hs := (sq_le_sq₀ (timeScale_pos hn hκ).le (Real.sqrt_nonneg _)).mpr hmin
  rw [Real.sq_sqrt (div_pos hl hd).le] at hs
  have hprod := (le_div_iff₀ hd).mp hs
  nlinarith only [hprod]

/-- The third scale restriction makes the entropy-comparison error at most `log 2`. -/
theorem timeScale_entropy_error_le {n : ℕ} {κ : ℝ} (hn : 0 < n) (hκ : 0 ≤ κ) :
    timeScale n κ * Real.sqrt (entropyRate n κ * Hn n) *
      (1 + Real.sqrt (tailScale n)) ≤ Real.log 2 := by
  have hb := entropyRate_pos hn hκ
  have hh := Hn_pos n
  have hd : 0 < Real.sqrt (entropyRate n κ * Hn n) *
      (1 + Real.sqrt (tailScale n)) := by positivity
  have hmin : timeScale n κ ≤ Real.log 2 /
      (Real.sqrt (entropyRate n κ * Hn n) * (1 + Real.sqrt (tailScale n))) :=
    (min_le_right _ _).trans (min_le_left _ _)
  simpa only [mul_assoc] using (le_div_iff₀ hd).mp hmin

/-- The fourth scale restriction makes the pairwise oscillation factor at most `1/4`. -/
theorem timeScale_oscillation_le (n : ℕ) (κ : ℝ) :
    4 * gradientFactor n κ * timeScale n κ *
      Real.sqrt (tailScale n * Hn n) ≤ 1 / 4 := by
  have hg := gradientFactor_pos n κ
  have ha := tailScale_pos n
  have hh := Hn_pos n
  have hd : 0 < 16 * gradientFactor n κ * Real.sqrt (tailScale n * Hn n) := by
    positivity
  have hmin : timeScale n κ ≤
      1 / (16 * gradientFactor n κ * Real.sqrt (tailScale n * Hn n)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hprod := (le_div_iff₀ hd).mp hmin
  nlinarith only [hprod]

theorem volumeFactor_pos (n : ℕ) (κ : ℝ) : 0 < volumeFactor n κ := by
  have ha := tailScale_pos n
  have hsub : 0 < 1 - 1 / tailScale n :=
    sub_pos.mpr ((div_lt_one₀ ha).mpr (one_lt_tailScale n))
  unfold volumeFactor
  positivity

theorem kernelBound_pos {n : ℕ} {κ : ℝ} (hn : 0 < n) (hκ : 0 ≤ κ) :
    0 < kernelBound n κ := by
  have hv := volumeFactor_pos n κ
  have ht := timeScale_pos hn hκ
  unfold kernelBound
  positivity

private theorem entropyRate_monotone (n : ℕ) : Monotone (entropyRate n) := by
  intro a b hab
  dsimp [entropyRate]
  linarith only [hab]

private theorem gradientFactor_monotone (n : ℕ) : Monotone (gradientFactor n) := by
  intro a b hab
  have he : Real.exp ((n : ℝ) + a) ≤ Real.exp ((n : ℝ) + b) :=
    Real.exp_le_exp.mpr (by linarith only [hab])
  exact mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos (by norm_num) _).le

/-- The scale decreases as the allowed dimensionless scalar deficit increases. -/
theorem timeScale_antitoneOn {n : ℕ} (hn : 0 < n) :
    AntitoneOn (timeScale n) (Ici 0) := by
  intro a ha b _ hab
  have hba := entropyRate_pos hn ha
  have hbab := entropyRate_monotone n hab
  have hga := gradientFactor_pos n a
  have hgab := gradientFactor_monotone n hab
  have hH := Hn_pos n
  have hA := tailScale_pos n
  have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hfirst : Real.sqrt (Real.log 2 / (2 * entropyRate n b)) ≤
      Real.sqrt (Real.log 2 / (2 * entropyRate n a)) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left hlog (by positivity)
      (mul_le_mul_of_nonneg_left hbab (by norm_num))
  have hden : Real.sqrt (entropyRate n a * Hn n) * (1 + Real.sqrt (tailScale n)) ≤
      Real.sqrt (entropyRate n b * Hn n) * (1 + Real.sqrt (tailScale n)) :=
    mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hbab hH.le)) (by positivity)
  have hsecond : Real.log 2 /
      (Real.sqrt (entropyRate n b * Hn n) * (1 + Real.sqrt (tailScale n))) ≤
      Real.log 2 /
      (Real.sqrt (entropyRate n a * Hn n) * (1 + Real.sqrt (tailScale n))) :=
    div_le_div_of_nonneg_left hlog (by positivity) hden
  have hthird : 1 / (16 * gradientFactor n b * Real.sqrt (tailScale n * Hn n)) ≤
      1 / (16 * gradientFactor n a * Real.sqrt (tailScale n * Hn n)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgab (by norm_num)) (Real.sqrt_nonneg _))
  exact min_le_min (min_le_min le_rfl hfirst) (min_le_min hsecond hthird)

/-- The center-volume coefficient decreases with the scalar deficit. -/
theorem volumeFactor_antitone (n : ℕ) : Antitone (volumeFactor n) := by
  intro a b hab
  have ha := tailScale_pos n
  have hsub : 0 < 1 - 1 / tailScale n :=
    sub_pos.mpr ((div_lt_one₀ ha).mpr (one_lt_tailScale n))
  have hden : 0 ≤ tailScale n - 1 := (sub_pos.mpr (one_lt_tailScale n)).le
  have hquot : ((n : ℝ) + a) / (tailScale n - 1) ≤
      ((n : ℝ) + b) / (tailScale n - 1) :=
    div_le_div_of_nonneg_right (by linarith only [hab]) hden
  have he := Real.exp_le_exp.mpr (neg_le_neg (Real.sqrt_le_sqrt hquot))
  exact mul_le_mul_of_nonneg_left he (by
    change 0 ≤ (1 - 1 / tailScale n) * (4 * Real.pi * Real.exp 1) ^ ((n : ℝ) / 2)
    positivity)

/-- A continuous choice of the admissible time scale, including `κ = 0`. -/
theorem continuousOn_timeScale {n : ℕ} (hn : 0 < n) :
    ContinuousOn (timeScale n) (Ici 0) := by
  have hB : ContinuousOn (entropyRate n) (Ici 0) := by
    unfold entropyRate
    fun_prop
  have hG : ContinuousOn (gradientFactor n) (Ici 0) := by
    unfold gradientFactor
    fun_prop
  have hfirst : ContinuousOn
      (fun κ => Real.sqrt (Real.log 2 / (2 * entropyRate n κ))) (Ici 0) :=
    (continuousOn_const.div (continuousOn_const.mul hB) (fun κ hκ => by
      have h := entropyRate_pos hn hκ
      exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) h.ne')).sqrt
  have hsecond : ContinuousOn
      (fun κ => Real.log 2 /
        (Real.sqrt (entropyRate n κ * Hn n) * (1 + Real.sqrt (tailScale n)))) (Ici 0) :=
    continuousOn_const.div ((hB.mul continuousOn_const).sqrt.mul continuousOn_const)
      (fun κ hκ => by
        have hb := entropyRate_pos hn hκ
        have hh := Hn_pos n
        positivity)
  have hthird : ContinuousOn
      (fun κ => 1 / (16 * gradientFactor n κ * Real.sqrt (tailScale n * Hn n))) (Ici 0) :=
    continuousOn_const.div ((continuousOn_const.mul hG).mul continuousOn_const)
      (fun κ _ => by
        have hg := gradientFactor_pos n κ
        have ha := tailScale_pos n
        have hh := Hn_pos n
        positivity)
  exact (continuousOn_const.inf hfirst).inf (hsecond.inf hthird)

/-- The center-volume coefficient is continuous even outside the parameter domain. -/
theorem continuous_volumeFactor (n : ℕ) : Continuous (volumeFactor n) := by
  unfold volumeFactor
  fun_prop

/-- The final numerical coefficient is continuous on the permitted parameter domain. -/
theorem continuousOn_kernelBound {n : ℕ} (hn : 0 < n) :
    ContinuousOn (kernelBound n) (Ici 0) := by
  exact (continuousOn_const.mul Real.continuous_exp.continuousOn).div
    ((continuous_volumeFactor n).continuousOn.mul ((continuousOn_timeScale hn).pow n))
    (fun κ hκ => by
      have hv := volumeFactor_pos n κ
      have ht := timeScale_pos hn hκ
      positivity)

/-- The final numerical coefficient is nondecreasing in the scalar deficit. -/
theorem kernelBound_monotoneOn {n : ℕ} (hn : 0 < n) :
    MonotoneOn (kernelBound n) (Ici 0) := by
  intro a ha b hb hab
  have htb := timeScale_pos hn hb
  have hva := volumeFactor_pos n a
  have hvb := volumeFactor_pos n b
  have ht : timeScale n b ^ n ≤ timeScale n a ^ n :=
    pow_le_pow_left₀ htb.le (timeScale_antitoneOn hn ha hb hab) n
  have hv : volumeFactor n b ≤ volumeFactor n a := volumeFactor_antitone n hab
  have hden : volumeFactor n b * timeScale n b ^ n ≤
      volumeFactor n a * timeScale n a ^ n :=
    mul_le_mul hv ht (pow_nonneg htb.le n) hva.le
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) (by norm_num))
    (mul_pos hvb (pow_pos htb n)) hden

end RicciFlow.Bamler.HeatKernelBootstrap
