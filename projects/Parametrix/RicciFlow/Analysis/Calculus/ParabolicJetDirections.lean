/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ParabolicDilation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exact parabolic weights for actual mixed derivative directions -/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A purely spatial direction has exactly the inverse square-root weight. -/
theorem norm_parabolicUndilation_space {h : ℝ} (hh : 0 < h) (v : E) :
    ‖parabolicUndilation h ((v, 0), 0)‖ = (Real.sqrt h)⁻¹ * ‖v‖ := by
  simp only [parabolicUndilation, zero_div, Prod.norm_def, norm_zero,
    norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hh))]
  rw [max_eq_left (by positivity), max_eq_left (by positivity)]

/-- An arbitrary pair of time directions has exactly the inverse-gap weight. -/
theorem norm_parabolicUndilation_time {h : ℝ} (hh : 0 < h) (w : ℝ × ℝ) :
    ‖parabolicUndilation h (((0 : E), w.1), w.2)‖ = h⁻¹ * ‖w‖ := by
  have he : parabolicUndilation h (((0 : E), w.1), w.2) =
      h⁻¹ • (((0 : E), w.1), w.2) := by
    simp only [parabolicUndilation, smul_zero, Prod.smul_mk, smul_eq_mul,
      div_eq_mul_inv, mul_comm]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]

/-- The exact tensor-slot product separates the spatial and temporal losses. -/
theorem prod_norm_parabolicUndilation_append {h : ℝ} (hh : 0 < h) (k l : ℕ)
    (v : Fin k → E) (w : Fin l → ℝ × ℝ) :
    (∏ i : Fin (k + l), ‖parabolicUndilation h
      (Fin.append (fun j => ((v j, 0), 0)) (fun j => (((0 : E), (w j).1), (w j).2)) i)‖) =
      (Real.sqrt h)⁻¹ ^ k * h⁻¹ ^ l * (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, norm_parabolicUndilation_space hh,
    norm_parabolicUndilation_time hh, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The unscaled mixed directions have the product of their original norms. -/
theorem prod_norm_mixed_directions (k l : ℕ) (v : Fin k → E) (w : Fin l → ℝ × ℝ) :
    (∏ i : Fin (k + l), ‖Fin.append (fun j => ((v j, 0), 0))
      (fun j => (((0 : E), (w j).1), (w j).2)) i‖) =
      (∏ i, ‖v i‖) * (∏ i, ‖w i‖) := by
  simpa only [parabolicUndilation, Real.sqrt_one, inv_one, one_smul, div_one,
    Prod.mk.eta, one_pow, one_mul] using
    prod_norm_parabolicUndilation_append (E := E) (h := 1) zero_lt_one k l v w

/-- The principal real power combines exactly with all derivative-slot weights. -/
theorem parabolic_weight_identity {h : ℝ} (hh : 0 < h) (a : ℝ) (k l : ℕ) :
    h ^ a * (Real.sqrt h)⁻¹ ^ k * h⁻¹ ^ l = h ^ (a - (k : ℝ) / 2 - l) := by
  have hs : (Real.sqrt h) ^ k = h ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hh.le]
    congr 1
    ring
  rw [Real.rpow_sub_natCast hh.ne', Real.rpow_sub hh, ← hs,
    div_eq_mul_inv, div_eq_mul_inv, inv_pow, inv_pow]

end RicciFlow.Analysis.Calculus
