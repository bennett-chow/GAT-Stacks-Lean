/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Integral smallness and a Lipschitz bound give pointwise smallness

The averaging principle behind the limit identities of Bamler III, arXiv:2009.03243v2,
`eq_q_infty_idenitities` (l.5753), at the row level: if `|v - q| ≤ a` on a set of mass `≥ c`,
then `(|v| - a) c ≤ ∫ |q|`. Stated for one measure and for a family of measures over a time
window (a parabolic neighbourhood `⋃_{σ ∈ J} {σ} × S σ`), with lower Lebesgue integrals, so that
no integrability or measurability of `q` is needed; only the sets are measurable.

* `ofReal_mul_measure_le_lintegral_abs`: `b ≤ |q|` on `S` gives `b μ(S) ≤ ∫⁻ |q| dμ`.
* `ofReal_sub_mul_measure_le_lintegral_abs`: `|v - q| ≤ a` on `S` gives
  `(|v| - a) μ(S) ≤ ∫⁻ |q| dμ`.
* `ofReal_sub_mul_mul_volume_le_lintegral_window`: the window version,
  `(|v| - a) c |J| ≤ ∫⁻_{σ ∈ J} ∫⁻ |q σ| dν_σ dσ` when `c ≤ ν_σ(S σ)` for `σ ∈ J`.
* `abs_le_of_window_lintegral_le`: the contrapositive used in practice: if moreover
  `∫⁻∫⁻ ≤ δ < (η - a) c |J|`, then `|v| ≤ η`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace RicciFlow.Bamler.Structure

variable {α : Type*} [MeasurableSpace α]

/-- **Mass times a lower bound is at most the integral**: `b ≤ |q|` on a measurable `S` gives
`b μ(S) ≤ ∫⁻ |q| dμ`. -/
theorem ofReal_mul_measure_le_lintegral_abs (μ : Measure α) {S : Set α} (hS : MeasurableSet S)
    (q : α → ℝ) {b : ℝ} (h : ∀ x ∈ S, b ≤ |q x|) :
    ENNReal.ofReal b * μ S ≤ ∫⁻ x, ENNReal.ofReal |q x| ∂μ := by
  calc ENNReal.ofReal b * μ S = ∫⁻ _ in S, ENNReal.ofReal b ∂μ := (setLIntegral_const S _).symm
    _ ≤ ∫⁻ x in S, ENNReal.ofReal |q x| ∂μ :=
      setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (h x hx)
    _ ≤ ∫⁻ x, ENNReal.ofReal |q x| ∂μ := setLIntegral_le_lintegral S _

/-- **The averaging principle on one measure**: `|v - q| ≤ a` on a measurable `S` gives
`(|v| - a) μ(S) ≤ ∫⁻ |q| dμ`. -/
theorem ofReal_sub_mul_measure_le_lintegral_abs (μ : Measure α) {S : Set α}
    (hS : MeasurableSet S) (q : α → ℝ) {v a : ℝ} (h : ∀ x ∈ S, |v - q x| ≤ a) :
    ENNReal.ofReal (|v| - a) * μ S ≤ ∫⁻ x, ENNReal.ofReal |q x| ∂μ := by
  refine ofReal_mul_measure_le_lintegral_abs μ hS q fun x hx => ?_
  have h1 := h x hx
  have h2 := abs_sub_abs_le_abs_sub v (q x)
  linarith

/-- **The averaging principle over a time window**: if `|v - q σ x| ≤ a` for `σ ∈ J` and
`x ∈ S σ`, and `c ≤ ν_σ(S σ)` for `σ ∈ J`, then
`(|v| - a) c |J| ≤ ∫⁻_{σ ∈ J} ∫⁻ |q σ| dν_σ dσ`. -/
theorem ofReal_sub_mul_mul_volume_le_lintegral_window (ν : ℝ → Measure α) {J : Set ℝ}
    (hJ : MeasurableSet J) (S : ℝ → Set α) (hS : ∀ σ ∈ J, MeasurableSet (S σ))
    (q : ℝ → α → ℝ) {v a : ℝ} {c : ℝ≥0∞} (h : ∀ σ ∈ J, ∀ x ∈ S σ, |v - q σ x| ≤ a)
    (hc : ∀ σ ∈ J, c ≤ ν σ (S σ)) :
    ENNReal.ofReal (|v| - a) * c * volume J ≤
      ∫⁻ σ in J, ∫⁻ x, ENNReal.ofReal |q σ x| ∂ν σ := by
  calc ENNReal.ofReal (|v| - a) * c * volume J =
        ∫⁻ _ in J, ENNReal.ofReal (|v| - a) * c := (setLIntegral_const J _).symm
    _ ≤ ∫⁻ σ in J, ∫⁻ x, ENNReal.ofReal |q σ x| ∂ν σ := by
      refine setLIntegral_mono' hJ fun σ hσ => ?_
      calc ENNReal.ofReal (|v| - a) * c ≤ ENNReal.ofReal (|v| - a) * ν σ (S σ) := by
            gcongr
            exact hc σ hσ
        _ ≤ _ := ofReal_sub_mul_measure_le_lintegral_abs (ν σ) (hS σ hσ) (q σ) (h σ hσ)

/-- **Pointwise smallness from window smallness**: with the hypotheses of
`ofReal_sub_mul_mul_volume_le_lintegral_window`, if the window integral is at most `δ ≥ 0` and
`δ < (η - a) c ℓ`, where `ν_σ(S σ) ≥ c ≥ 0` and `|J| = ℓ ≥ 0`, then `|v| ≤ η`. -/
theorem abs_le_of_window_lintegral_le (ν : ℝ → Measure α) {J : Set ℝ}
    (hJ : MeasurableSet J) (S : ℝ → Set α) (hS : ∀ σ ∈ J, MeasurableSet (S σ))
    (q : ℝ → α → ℝ) {v a η δ c ℓ : ℝ} (hc0 : 0 ≤ c) (hℓ0 : 0 ≤ ℓ) (hδ0 : 0 ≤ δ)
    (h : ∀ σ ∈ J, ∀ x ∈ S σ, |v - q σ x| ≤ a)
    (hc : ∀ σ ∈ J, ENNReal.ofReal c ≤ ν σ (S σ)) (hJℓ : volume J = ENNReal.ofReal ℓ)
    (hI : ∫⁻ σ in J, ∫⁻ x, ENNReal.ofReal |q σ x| ∂ν σ ≤ ENNReal.ofReal δ)
    (hδ : δ < (η - a) * c * ℓ) : |v| ≤ η := by
  by_contra hv'
  have hv : η < |v| := not_le.1 hv'
  have hlow := ofReal_sub_mul_mul_volume_le_lintegral_window ν hJ S hS q h hc
  rw [hJℓ] at hlow
  have hcℓ : 0 ≤ c * ℓ := mul_nonneg hc0 hℓ0
  have hηa : 0 < η - a := by
    by_contra hneg'
    have hneg : η - a ≤ 0 := not_lt.1 hneg'
    have : (η - a) * c * ℓ ≤ 0 := by
      rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg hneg hcℓ
    linarith
  have hva : 0 ≤ |v| - a := by linarith
  rw [← ENNReal.ofReal_mul hva, ← ENNReal.ofReal_mul (mul_nonneg hva hc0)] at hlow
  have h2 := (ENNReal.ofReal_le_ofReal_iff hδ0).1 (hlow.trans hI)
  have h3 : (η - a) * c * ℓ ≤ (|v| - a) * c * ℓ := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hcℓ
  linarith

end RicciFlow.Bamler.Structure
