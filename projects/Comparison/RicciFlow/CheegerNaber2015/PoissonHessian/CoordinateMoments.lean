/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.DyadicOscillation

/-! # All positive moments from local Hessian oscillation and one outer-ball mean -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace DifferentialGeometry.PoissonHessian

theorem rpow_add_le_pow_two_mul {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have h : a+b ≤ 2*max a b := by have := le_max_left a b; have := le_max_right a b; linarith
  apply (Real.rpow_le_rpow (add_nonneg ha hb) h hq).trans
  rw [Real.mul_rpow (by norm_num) (ha.trans (le_max_left ..))]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  rcases le_total a b with h'|h'
  · rw [max_eq_right h']; linarith [Real.rpow_nonneg ha q]
  · rw [max_eq_left h']; linarith [Real.rpow_nonneg hb q]

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A uniform bound on the mean of the component on the ball, combined with its BMO estimate
on an enlargement, bounds the uncentered moment for every positive exponent. -/
theorem lintegral_rpow_of_bmo_and_mean {u : E → ℝ} {x : E} {r M A q : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 ≤ A) (hq : 0 < q) (hu : Measurable u)
    (hi : IntegrableOn u (ball x (6 * r)) volume)
    (hBMO : ∀ z : E, ∀ s : ℝ, 0 < s → closedBall z s ⊆ ball x (6 * r) →
      (⨍ w in ball z s, ‖u w - ⨍ y in ball z s, u y‖) ≤ M)
    (hm : ‖⨍ y in ball x r, u y‖ ≤ A) :
    (∫⁻ y in ball x r, ENNReal.ofReal (‖u y‖ ^ q)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ q * (oscillationMoment n q M + A ^ q)) * volume (ball x r) := by
  let b := ⨍ y in ball x r, u y
  let F (z : E) := ‖u z-b‖ ^ q
  let C := (2 : ℝ)^q
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  have hAq : 0 ≤ A ^ q := Real.rpow_nonneg hA _
  have hF (z : E) : 0 ≤ F z := Real.rpow_nonneg (norm_nonneg _) _
  have hosc : 0 ≤ oscillationMoment n q M := by
    unfold oscillationMoment
    have := (DeGiorgi.C_JN_pos n).le
    have := (Real.Gamma_pos_of_pos hq).le
    positivity
  have hpoint (z : E) : ‖u z‖ ^ q ≤ C * (F z + A ^ q) := by
    have h := norm_add_le (u z - b) b
    rw [sub_add_cancel] at h
    exact (Real.rpow_le_rpow (norm_nonneg _) (h.trans (add_le_add le_rfl hm)) hq.le).trans
      (rpow_add_le_pow_two_mul (norm_nonneg _) hA hq.le)
  have HH := lintegral_oscillation_rpow_of_bmo hr hM hq hu hi hBMO
  change (∫⁻ z in ball x r, ENNReal.ofReal (F z)) ≤ _ at HH
  apply (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpoint z)).trans
  simp_rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add (hF _) hAq]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_right _ measurable_const,
    setLIntegral_const,ENNReal.ofReal_mul hC,ENNReal.ofReal_add hosc hAq,mul_assoc,add_mul]
  exact mul_le_mul' le_rfl (add_le_add HH le_rfl)

end DifferentialGeometry.PoissonHessian
