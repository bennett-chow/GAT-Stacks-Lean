/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quartic cutoff and global polynomial lower supports

The cutoff is continuous, decreasing, one below zero and zero above one.
At contacts in [0,1), the lower polynomial has the transition polynomial's
second jet. At zero the piecewise cutoff itself has no second derivative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Real
/-- A continuous descending cutoff, flat below zero and vanishing above one. -/
def quarticCutoff (x : ℝ) : ℝ := max 0 (1 - (max 0 x) ^ 2) ^ 2

theorem continuous_quarticCutoff : Continuous quarticCutoff := by
  unfold quarticCutoff
  fun_prop

theorem quarticCutoff_eq_one {x : ℝ} (hx : x ≤ 0) : quarticCutoff x = 1 := by
  simp [quarticCutoff, max_eq_left hx]

theorem quarticCutoff_eq_zero {x : ℝ} (hx : 1 ≤ x) : quarticCutoff x = 0 := by
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hs : 1 - x ^ 2 ≤ 0 := by nlinarith
  simp [quarticCutoff, max_eq_right hx0, max_eq_left hs]

theorem quarticCutoff_eq_polynomial {x : ℝ} (hx : x ∈ Icc 0 1) :
    quarticCutoff x = (1 - x ^ 2) ^ 2 := by
  have hs : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1,hx.2]
  simp [quarticCutoff, max_eq_right hx.1, max_eq_right hs]

theorem quarticCutoff_mem_Icc (x : ℝ) : quarticCutoff x ∈ Icc 0 1 := by
  have h : max 0 (1 - (max 0 x) ^ 2) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact le_max_left _ _
    · apply max_le zero_le_one
      nlinarith [sq_nonneg (max 0 x)]
  exact ⟨sq_nonneg _, by unfold quarticCutoff; nlinarith [h.1,h.2]⟩

theorem antitone_quarticCutoff : Antitone quarticCutoff := by
  intro x y hxy
  have hg : (max 0 x) ^ 2 ≤ (max 0 y) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 hxy) 2
  have hh : max 0 (1 - (max 0 y) ^ 2) ≤ max 0 (1 - (max 0 x) ^ 2) :=
    max_le_max_left 0 (sub_le_sub_left hg 1)
  exact pow_le_pow_left₀ (le_max_left _ _) hh 2
end Real
namespace Real
/-- A global polynomial lower support, matching the transition polynomial's second jet at z in
  [0,1). -/
def quarticCutoffLower (z x : ℝ) : ℝ :=
  (1 - x ^ 2) ^ 2 - ((2 / (1 - z)) ^ 4 + 1) * (x - z) ^ 4

theorem quarticCutoffLower_le {z : ℝ} (hz : z ∈ Ico 0 1) (x : ℝ) :
    quarticCutoffLower z x ≤ quarticCutoff x := by
  have hc : 0 ≤ (2 / (1 - z)) ^ 4 := by positivity
  have hp : 0 ≤ (x - z) ^ 4 := by positivity
  by_cases hx : x ≤ 0
  · rw [quarticCutoff_eq_one hx]
    have hs : x ^ 2 ≤ (x - z) ^ 2 := by nlinarith [hz.1, sq_nonneg z]
    have hs4 := pow_le_pow_left₀ (sq_nonneg x) hs 2
    dsimp [quarticCutoffLower]
    nlinarith [mul_nonneg hc hp, sq_nonneg x]
  by_cases hx1 : 1 ≤ x
  · rw [quarticCutoff_eq_zero hx1]
    have hg : 0 < 1 - z := sub_pos.mpr hz.2
    have hlin : (x + 1) * (1 - z) ≤ 2 * (x - z) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ x - 1) (by linarith [hz.1] : 0 ≤ 1 + z)]
    have hlin' : x + 1 ≤ (2 / (1 - z)) * (x - z) := by
      simpa only [div_mul_eq_mul_div] using (le_div_iff₀ hg).mpr hlin
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ x + 1) hlin' 4
    rw [mul_pow] at hpow
    have hP : |1 - x ^ 2| ≤ (x + 1) ^ 2 := by
      apply abs_le.mpr
      constructor <;> nlinarith [sq_nonneg x]
    have hP2 := (sq_le_sq₀ (abs_nonneg (1 - x ^ 2)) (sq_nonneg (x + 1))).mpr hP
    rw [sq_abs] at hP2
    dsimp [quarticCutoffLower]
    nlinarith
  · rw [quarticCutoff_eq_polynomial ⟨le_of_not_ge hx, le_of_not_ge hx1⟩]
    exact sub_le_self _ (mul_nonneg (by positivity) hp)

theorem quarticCutoffLower_self {z : ℝ} (hz : z ∈ Ico 0 1) :
    quarticCutoffLower z z = quarticCutoff z := by
  rw [quarticCutoff_eq_polynomial ⟨hz.1,hz.2.le⟩]
  simp [quarticCutoffLower]

theorem contDiff_quarticCutoffLower (z : ℝ) : ContDiff ℝ ∞ (quarticCutoffLower z) := by
  unfold quarticCutoffLower
  fun_prop
end Real
namespace Real
theorem hasDerivAt_quarticCutoffLower (z x : ℝ) :
    HasDerivAt (quarticCutoffLower z)
      (-4 * x * (1 - x ^ 2) - ((2 / (1 - z)) ^ 4 + 1) * 4 * (x - z) ^ 3) x := by
  convert! (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).pow 2).sub
    ((((hasDerivAt_id x).sub_const z).pow 4).const_mul ((2 / (1 - z)) ^ 4 + 1)) using 1
  simp only [id_eq, Pi.sub_apply, Pi.pow_apply]
  ring

theorem deriv_quarticCutoffLower (z x : ℝ) :
    deriv (quarticCutoffLower z) x =
      -4 * x * (1 - x ^ 2) - ((2 / (1 - z)) ^ 4 + 1) * 4 * (x - z) ^ 3 :=
  (hasDerivAt_quarticCutoffLower z x).deriv

theorem hasDerivAt_deriv_quarticCutoffLower (z : ℝ) :
    HasDerivAt (deriv (quarticCutoffLower z)) (-4 + 12 * z ^ 2) z := by
  rw [show deriv (quarticCutoffLower z) = fun x =>
    -4 * x * (1 - x ^ 2) - ((2 / (1 - z)) ^ 4 + 1) * 4 * (x - z) ^ 3 from
      funext (deriv_quarticCutoffLower z)]
  convert! (((hasDerivAt_id z).const_mul (-4)).mul
    ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).pow 2))).sub
    ((((hasDerivAt_id z).sub_const z).pow 3).const_mul
      (((2 / (1 - z)) ^ 4 + 1) * 4)) using 1
  simp only [id_eq, Pi.sub_apply, Pi.pow_apply]
  ring

/-- The polynomial lower support satisfies the scalar subsolution inequality. -/
theorem quarticCutoffLower_operator_bound {z B w : ℝ}
    (hz : z ∈ Ico 0 1) (hB : 0 ≤ B) (hw : 0 < w) :
    -((B * w + 3) ^ 2 / (2 * w ^ 2)) * quarticCutoff z ≤
      B / w * deriv (quarticCutoffLower z) z +
        (1 / w ^ 2) * deriv (deriv (quarticCutoffLower z)) z := by
  rw [deriv_quarticCutoffLower, (hasDerivAt_deriv_quarticCutoffLower z).deriv,
    quarticCutoff_eq_polynomial ⟨hz.1,hz.2.le⟩]
  simp only [sub_self, zero_pow (by norm_num : (3 : ℕ) ≠ 0), mul_zero, sub_zero]
  have hq : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1,hz.2]
  have hbw : 0 ≤ B * w := mul_nonneg hB hw.le
  have hz1 : 0 ≤ 1 - z := (sub_pos.mpr hz.2).le
  have hrest : 0 ≤ 4 * (B * w) * (1 - z) * (1 - z ^ 2) := by positivity
  have hsq := sq_nonneg ((B * w + 3) * (1 - z ^ 2) - 4)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * w ^ 2)).mp
  field_simp
  nlinarith
end Real
