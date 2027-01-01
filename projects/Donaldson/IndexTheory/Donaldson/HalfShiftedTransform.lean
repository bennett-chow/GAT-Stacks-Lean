import IndexTheory.Donaldson.HalfShiftedTheta
import Mathlib.Algebra.Ring.Int.Parity

/-!
# The exact `TS` transformation of the half-shifted theta constant

The modular action is a left action, so `TS τ = T (S τ) = 1 - 1/τ`.
The square-root factor is exactly mathlib's principal complex power from the
two-variable functional equation; no change of branch is made.
-/

namespace IndexTheory.Donaldson
open Complex
open scoped UpperHalfPlane

/-- Translation by one inserts the sign determined by the parity of `n`.
The proof uses `n² - n ∈ 2ℤ`, with the phase checked term by term. -/
theorem jacobiTheta_one_add_eq_jacobiTheta₂ (τ : ℂ) :
    jacobiTheta (1 + τ) = jacobiTheta₂ (1 / 2) τ := by
  apply tsum_congr
  intro n
  rw [jacobiTheta₂_term]
  apply exp_eq_exp_iff_exists_int.mpr
  obtain ⟨k, hk⟩ := (Int.even_mul_pred_self n).two_dvd
  refine ⟨k, ?_⟩
  have hc : (n : ℂ) * ((n : ℂ) - 1) = 2 * (k : ℂ) := by
    exact_mod_cast hk
  linear_combination (Real.pi * I) * hc

/-- Exact transformation, derived from the two-variable theta functional
equation at `z = τ/2`. -/
theorem jacobiTheta_TS_smul (τ : ℍ) :
    jacobiTheta (ModularGroup.T • (ModularGroup.S • τ) : ℍ) =
      (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) * halfShiftedTheta τ := by
  have hτ : (τ : ℂ) ≠ 0 := by
    intro hz
    have hi := congrArg Complex.im hz
    have hp := τ.im_pos
    simp at hi
    exact (ne_of_gt hp) hi
  have hj := theta_S_factor_ne_zero τ
  have hz : ((τ : ℂ) / 2) / τ = 1 / 2 := by field_simp
  have he : -Real.pi * I * ((τ : ℂ) / 2) ^ 2 / τ = -Real.pi * I * τ / 4 := by
    field_simp
    ring
  have hf := jacobiTheta₂_functional_equation ((τ : ℂ) / 2) τ
  rw [hz, he] at hf
  rw [halfShiftedTheta_eq_jacobiTheta₂, hf]
  have hcancel : exp (Real.pi * I * (τ : ℂ) / 4) *
      exp (-Real.pi * I * τ / 4) = 1 := by
    rw [← exp_add]
    rw [show Real.pi * I * (τ : ℂ) / 4 + -Real.pi * I * τ / 4 = 0 by ring,
      exp_zero]
  have harg : ((ModularGroup.T • (ModularGroup.S • τ) : ℍ) : ℂ) =
      1 + (-1 / (τ : ℂ)) := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.modular_S_smul,
      UpperHalfPlane.coe_vadd]
    simp [inv_neg, div_eq_mul_inv]
  rw [harg, jacobiTheta_one_add_eq_jacobiTheta₂]
  calc
    jacobiTheta₂ (1 / 2) (-1 / (τ : ℂ)) =
        ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ) *
          (1 / (-I * (τ : ℂ)) ^ (1 / 2 : ℂ))) *
          (exp (Real.pi * I * τ / 4) * exp (-Real.pi * I * τ / 4)) *
          jacobiTheta₂ (1 / 2) (-1 / (τ : ℂ)) := by
      rw [mul_one_div_cancel hj, hcancel, one_mul, one_mul]
    _ = _ := by ring

theorem jacobiTheta_TS_ne_zero_of_half_le_im (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    jacobiTheta (ModularGroup.T • (ModularGroup.S • τ) : ℍ) ≠ 0 := by
  rw [jacobiTheta_TS_smul]
  exact mul_ne_zero (theta_S_factor_ne_zero τ)
    (halfShiftedTheta_ne_zero_of_half_le_im hτ)

end IndexTheory.Donaldson
