/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Common superlevel volume from positive density overlap -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace MeasureTheory

/-- Two bounded probability densities with positive overlap have a quantitatively
large common superlevel set under the original finite measure. -/
theorem common_superlevel_volume
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {u v : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hui : Integrable u μ) (hvi : Integrable v μ)
    (hun : ∫ x, u x ∂μ = 1) (hvn : ∫ x, v x ∂μ = 1)
    {U V c : ℝ} (hU : 0 < U) (hV : 0 < V) (hc : 0 < c)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (huU : ∀ x, u x ≤ U) (hvV : ∀ x, v x ≤ V)
    (hlower : c ≤ ∫ x, u x * v x ∂μ) :
    let S := {x | c / 4 ≤ u x} ∩ {x | c / 4 ≤ v x}
    MeasurableSet S ∧ 0 < c / (2 * U * V) ∧
      c / (2 * U * V) ≤ μ.real S := by
  intro S
  have hprod : Integrable (fun x => u x * v x) μ :=
    hvi.bdd_mul hu.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hu0 x)] using huU x)
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const hu).inter (measurableSet_le measurable_const hv)
  have ha : 0 ≤ c / 4 := by positivity
  have hind : Integrable (S.indicator (fun _ : X => (1 : ℝ))) μ :=
    (integrable_const 1).indicator hS
  have hi1 : Integrable (fun x => c / 4 * u x + c / 4 * v x) μ :=
    (hui.const_mul (c / 4)).add (hvi.const_mul (c / 4))
  have hi2 : Integrable (fun x => U * V * S.indicator (fun _ : X => (1 : ℝ)) x) μ :=
    hind.const_mul (U * V)
  have hi : Integrable (fun x => c / 4 * u x + c / 4 * v x +
      U * V * S.indicator (fun _ : X => (1 : ℝ)) x) μ := hi1.add hi2
  have hm := integral_mono hprod hi (show ∀ x,
      u x * v x ≤ c / 4 * u x + c / 4 * v x +
        U * V * S.indicator (fun _ : X => (1 : ℝ)) x from by
    intro x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hp := mul_le_mul (huU x) (hvV x) (hv0 x) hU.le
      nlinarith only [hp, mul_nonneg ha (hu0 x), mul_nonneg ha (hv0 x)]
    · rw [indicator_of_notMem hx, mul_zero, add_zero]
      by_cases hux : c / 4 ≤ u x
      · have hvx : v x < c / 4 := lt_of_not_ge (fun hh => hx ⟨hux, hh⟩)
        have hp := mul_le_mul_of_nonneg_left hvx.le (hu0 x)
        nlinarith only [hp, mul_nonneg ha (hv0 x)]
      · have hp := mul_le_mul_of_nonneg_right (lt_of_not_ge hux).le (hv0 x)
        nlinarith only [hp, mul_nonneg ha (hu0 x)])
  rw [integral_add hi1 hi2, integral_add (hui.const_mul (c / 4)) (hvi.const_mul (c / 4)),
    integral_const_mul, integral_const_mul, integral_const_mul, hun, hvn,
    integral_indicator_const 1 hS, smul_eq_mul, mul_one] at hm
  refine ⟨hS, by positivity, (div_le_iff₀ (by positivity : 0 < 2 * U * V)).mpr ?_⟩
  nlinarith only [hlower, hm]

private theorem potential_le_log_of_density_lower {a c f u : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hdef : u = c * Real.exp (-f)) (hu : a ≤ u) :
    f ≤ Real.log (c / a) := by
  have hh := Real.log_le_log ha hu
  rw [hdef, Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp] at hh
  rw [Real.log_div hc.ne' ha.ne']
  linarith only [hh]

/-- Positive overlap gives one measurable set controlling both actual logarithmic
potentials and its original volume. All constants are explicit. -/
theorem common_potential_sublevel_volume
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {u v f g : X → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hui : Integrable u μ) (hvi : Integrable v μ)
    (hun : ∫ x, u x ∂μ = 1) (hvn : ∫ x, v x ∂μ = 1)
    {U V c c₀ c₁ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc : 0 < c)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x)
    (huU : ∀ x, u x ≤ U) (hvV : ∀ x, v x ≤ V)
    (huf : ∀ x, u x = c₀ * Real.exp (-f x))
    (hvg : ∀ x, v x = c₁ * Real.exp (-g x))
    (hlower : c ≤ ∫ x, u x * v x ∂μ) :
    let C := max (Real.log (c₀ / (c / 4))) (Real.log (c₁ / (c / 4)))
    ∃ S : Set X, MeasurableSet S ∧
      (∀ x ∈ S, f x ≤ C ∧ g x ≤ C) ∧
      0 < c / (2 * U * V) ∧ c / (2 * U * V) ≤ μ.real S := by
  intro C
  let S := {x | c / 4 ≤ u x} ∩ {x | c / 4 ≤ v x}
  obtain ⟨hS, hpos, hvol⟩ := common_superlevel_volume μ hu hv hui hvi hun hvn
    hU hV hc hu0 hv0 huU hvV hlower
  refine ⟨S, hS, ?_, hpos, hvol⟩
  intro x hx
  exact ⟨(potential_le_log_of_density_lower (by positivity) hc₀ (huf x) hx.1).trans
      (le_max_left _ _),
    (potential_le_log_of_density_lower (by positivity) hc₁ (hvg x) hx.2).trans
      (le_max_right _ _)⟩


end MeasureTheory
