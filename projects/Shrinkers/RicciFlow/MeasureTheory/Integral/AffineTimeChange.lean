/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Ring

/-! # Exact affine time change for nonnegative integrals -/

set_option autoImplicit false
noncomputable section
open Set
open scoped ENNReal

namespace MeasureTheory

/-- The inverse Jacobian cancels a positive affine time change on an
arbitrary restricted set. Neither measurability nor integrability of the
nonnegative integrand is required, and infinite integrals are retained. -/
theorem lintegral_affine_preimage (f : ℝ → ℝ≥0∞) (s : Set ℝ)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) :
    (∫⁻ t in (fun r : ℝ => t₀ + r / c) ⁻¹' s,
      ENNReal.ofReal c⁻¹ * f (t₀ + t / c)) = ∫⁻ t in s, f t := by
  let e : ℝ ≃ᵐ ℝ :=
    { toFun := fun t => t₀ + t / c
      invFun := fun t => c * (t - t₀)
      left_inv := fun t => by
        change c * (t₀ + t / c - t₀) = t
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
      right_inv := fun t => by
        change t₀ + c * (t - t₀) / c = t
        rw [mul_div_cancel_left₀ _ hc.ne']
        ring
      measurable_toFun := (continuous_const.add (continuous_id.div_const c)).measurable
      measurable_invFun := (continuous_const.mul (continuous_id.sub continuous_const)).measurable }
  have hmap : Measure.map e volume = ENNReal.ofReal c • (volume : Measure ℝ) := by
    change Measure.map (fun t : ℝ => t₀ + t / c) volume = _
    have hfun : (fun t : ℝ => t₀ + t / c) =
        (fun t : ℝ => t₀ + t) ∘ (fun t : ℝ => c⁻¹ * t) := by
      funext t
      simp only [Function.comp_def, div_eq_inv_mul]
    rw [hfun, ← Measure.map_map (measurable_const_add t₀) (measurable_const_mul c⁻¹),
      Real.map_volume_mul_left (inv_ne_zero hc.ne'), inv_inv, abs_of_pos hc,
      Measure.map_smul _ (measurable_const_add t₀).aemeasurable,
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
  have hp : MeasurePreserving e volume (ENNReal.ofReal c • (volume : Measure ℝ)) :=
    ⟨e.measurable, hmap⟩
  have he := hp.setLIntegral_comp_preimage_emb e.measurableEmbedding f s
  rw [setLIntegral_smul_measure] at he
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  change ENNReal.ofReal c⁻¹ * (∫⁻ t in e ⁻¹' s, f (e t)) = _
  rw [he, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

end MeasureTheory
