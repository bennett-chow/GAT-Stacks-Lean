/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Metric.SelectedClockSteps
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Sharp distance recovery from capped observations

At a fixed transverse scale the endpoint cost need only be finite. First
remove the cap, then take the length to infinity and finally the width.
The clock may depend on both scales. No convergence uniform in the scales
or in the caps is needed.
-/

open MeasureTheory Filter
open scoped Topology NNReal

namespace Metric

variable {Z : Type*} [PseudoMetricSpace Z]

/-- The clipped comparison after the source and truncation limits. The
estimate is required for arbitrarily large *fixed* caps on each clock. -/
def HasClippedDistanceBounds (γ : ℝ → Z) (a : ℝ) : Prop :=
  ∃ (C : ℝ) (E : ℕ → ℝ), ∀ᶠ R : ℕ in atTop, ∀ᶠ L : ℕ in atTop,
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ (∀ᶠ i in atTop, 0 < τ i) ∧
      ∀ᶠ M : ℝ in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        min (dist (γ a) (γ (a + L * √(τ i))) / √(τ i)) M ≤
          E R + √(L * ((L : ℝ) + E R + C * L / R ^ 2)) + ε

/-- Recover a unit bound even if the endpoint cost grows arbitrarily quickly
as a function of the transverse scale. -/
theorem HasClippedDistanceBounds.selected {γ : ℝ → Z} {a : ℝ}
    (h : HasClippedDistanceBounds γ a) : HasSelectedStepBound γ a 1 := by
  obtain ⟨C, E, hscales⟩ := h
  have nat : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hC : Tendsto (fun R : ℕ => C / (R : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp nat)
  have root : Tendsto (fun R : ℕ => √(1 + C / (R : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa using (hC.const_add 1).sqrt
  refine hasSelectedStepBound_of_tendsto γ a root ?_
  filter_upwards [hscales] with R hR
  have hE : Tendsto (fun L : ℕ => E R / (L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop nat
  have hl : Tendsto (fun L : ℕ => E R / L + √(1 + E R / L + C / (R : ℝ) ^ 2))
      atTop (𝓝 (√(1 + C / (R : ℝ) ^ 2))) := by
    simpa using hE.add (((hE.const_add 1).add_const (C / (R : ℝ) ^ 2)).sqrt)
  refine hasSelectedStepBound_of_tendsto γ a hl ?_
  filter_upwards [hR, eventually_gt_atTop (0 : ℕ)] with L hL hLpos
  obtain ⟨τ, hτ, hpos, hcap⟩ := hL
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hLpos
  let B := E R + √(L * ((L : ℝ) + E R + C * L / R ^ 2))
  have eq : B / L = E R / L + √(1 + E R / L + C / (R : ℝ) ^ 2) := by
    unfold B
    rw [add_div, show (L : ℝ) * (L + E R + C * L / R ^ 2) =
        (L : ℝ) ^ 2 * (1 + E R / L + C / R ^ 2) by
      simp only [div_eq_mul_inv]
      have hi := mul_inv_cancel₀ hL'.ne'
      linear_combination - (L : ℝ) * E R * hi,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL'.le, mul_div_cancel_left₀ _ hL'.ne']
  rw [← eq]
  refine hasSelectedStepBound_of_eventual_sqrt_clock_budget γ a hτ hpos hL' ?_
  intro ε hε
  obtain ⟨M, hM, big⟩ := (hcap.and (eventually_gt_atTop (B + ε))).exists
  filter_upwards [hM ε hε] with i hi
  exact (min_le_iff.mp hi).resolve_right (not_le.mpr big)

/-- Along one segment for each ordered pair, the comparison need only hold
at almost every interior point. No metric differentiability is assumed. -/
theorem isometry_of_clipped_distance_bounds {X : Type*} [PseudoMetricSpace X]
    {f : X → Z} {K : ℝ≥0} (hf : LipschitzWith K f)
    (reverse : ∀ x y, dist x y ≤ dist (f x) (f y))
    (segments : ∀ x y : X, ∃ γ : ℝ → X, LipschitzWith 1 γ ∧ γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ᵐ a ∂volume.restrict (Set.Ioo 0 (dist x y)), HasClippedDistanceBounds (f ∘ γ) a) :
    Isometry f := by
  rw [isometry_iff_dist_eq]
  intro x y
  obtain ⟨γ, hγ, hx, hy, hs⟩ := segments x y
  rw [restrict_Ioo_eq_restrict_Icc] at hs
  have le := dist_endpoints_le_of_ae_selected_steps (hf.comp hγ) dist_nonneg
    (hs.mono fun _ h => h.selected)
  exact le_antisymm (by simpa [Function.comp_def, hx, hy] using le) (reverse x y)

end Metric
