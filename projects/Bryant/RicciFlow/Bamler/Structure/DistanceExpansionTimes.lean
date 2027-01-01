/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.Splitting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Time and scale budgets for the distance-expansion short step -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- The original common band and terminal-time separation bound both
backward gaps, with no choice of the earlier terminal pole. -/
theorem distanceExpansion_terminal_gap_bounds {T₀ T₁ t β r : ℝ}
    (hβ : 0 < β) (hgap : |T₀ - T₁| ≤ β⁻¹ * r ^ 2)
    (ht : t ∈ Icc (min T₀ T₁ - β⁻¹ * r ^ 2) (min T₀ T₁ - β * r ^ 2)) :
    (β * r ^ 2 ≤ T₀ - t ∧ T₀ - t ≤ 2 * β⁻¹ * r ^ 2) ∧
      (β * r ^ 2 ≤ T₁ - t ∧ T₁ - t ≤ 2 * β⁻¹ * r ^ 2) := by
  have hc : 0 ≤ β⁻¹ * r ^ 2 := mul_nonneg (inv_nonneg.mpr hβ.le) (sq_nonneg r)
  have h₀ : T₀ - min T₀ T₁ ≤ β⁻¹ * r ^ 2 := by
    have hh : T₀ - β⁻¹ * r ^ 2 ≤ min T₀ T₁ :=
      le_min (by linarith only [hc]) (by linarith only [(abs_le.mp hgap).2])
    linarith only [hh]
  have h₁ : T₁ - min T₀ T₁ ≤ β⁻¹ * r ^ 2 := by
    have hh : T₁ - β⁻¹ * r ^ 2 ≤ min T₀ T₁ :=
      le_min (by linarith only [(abs_le.mp hgap).1]) (by linarith only [hc])
    linarith only [hh]
  constructor
  · constructor
    · linarith only [ht.2, min_le_left T₀ T₁]
    · linarith only [ht.1, h₀]
  · constructor
    · linarith only [ht.2, min_le_right T₀ T₁]
    · linarith only [ht.1, h₁]

/-- The quarter-step initial time and half-step forward origin fit the
selfsimilar target band and all heat-test scale inequalities. This is a
pure time calculation; it applies separately to either terminal pole. -/
theorem distanceExpansion_shifted_time_bounds {T w v β r : ℝ}
    (hβ : β ∈ Ioc (0 : ℝ) 1) (hr : 0 < r) (hwv : w ≤ v)
    (hshort : v - w ≤ β * r ^ 2 / 2)
    (hlower : β * r ^ 2 ≤ T - v) (hupper : T - w ≤ 2 * β⁻¹ * r ^ 2) :
    let u := w - β * r ^ 2 / 4
    let s := w - β * r ^ 2 / 2
    (β / 4 ∈ Ioo (0 : ℝ) 1) ∧ u < w ∧ u ≤ v ∧
      u - s = (β / 4) * r ^ 2 ∧ w - u = (β / 4) * r ^ 2 ∧
      Icc u v ⊆ Icc (splittingStart T (β / 4) r) (splittingEnd T (β / 4) r) ∧
      v - s ≤ T - v ∧ 1 ≤ (T - u) / (u - s) ∧
      (T - u) / (u - s) ≤ 8 * β⁻¹ ^ 2 + 1 ∧
      T - w ≤ (8 * β⁻¹ ^ 2) * (w - u) ∧
      v - u ≤ (3 * β / 4) * r ^ 2 ∧ T - u ≤ 3 * β⁻¹ * r ^ 2 := by
  let u := w - β * r ^ 2 / 4
  let s := w - β * r ^ 2 / 2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hβr : 0 < β * r ^ 2 := mul_pos hβ.1 hr2
  have hβinv : β ≤ β⁻¹ := hβ.2.trans ((one_le_inv₀ hβ.1).mpr hβ.2)
  have hβr_le := mul_le_mul_of_nonneg_right hβinv hr2.le
  have hεinv : (β / 4)⁻¹ = 4 * β⁻¹ := by ring
  have hσ : u - s = (β / 4) * r ^ 2 := by dsimp only [u, s]; ring
  have hΔ : w - u = (β / 4) * r ^ 2 := by dsimp only [u]; ring
  have hσpos : 0 < u - s := by
    rw [hσ]
    exact mul_pos (div_pos hβ.1 (by norm_num)) hr2
  have huw : u < w := by dsimp only [u]; linarith only [hβr]
  have huv : u ≤ v := huw.le.trans hwv
  have hband : Icc u v ⊆ Icc (splittingStart T (β / 4) r)
      (splittingEnd T (β / 4) r) := by
    apply Icc_subset_Icc
    · dsimp only [splittingStart, u]
      rw [hεinv]
      nlinarith only [hupper, hβr_le, hβr]
    · dsimp only [splittingEnd]
      nlinarith only [hlower, hβr]
  have hshort' : v - s ≤ T - v := by
    dsimp only [s]
    linarith only [hshort, hlower]
  have hratio : 1 ≤ (T - u) / (u - s) := (one_le_div hσpos).mpr
    (by linarith only [hshort', huv])
  have hcoeff : (8 * β⁻¹ ^ 2 + 1) * ((β / 4) * r ^ 2) =
      2 * β⁻¹ * r ^ 2 + β * r ^ 2 / 4 := by
    field_simp [hβ.1.ne']
    ring
  have hratio_upper : (T - u) / (u - s) ≤ 8 * β⁻¹ ^ 2 + 1 := by
    apply (div_le_iff₀ hσpos).mpr
    rw [hσ, hcoeff]
    dsimp only [u]
    linarith only [hupper]
  have hterminal : T - w ≤ (8 * β⁻¹ ^ 2) * (w - u) := by
    rw [hΔ]
    have heq : (8 * β⁻¹ ^ 2) * ((β / 4) * r ^ 2) = 2 * β⁻¹ * r ^ 2 := by
      field_simp [hβ.1.ne']
      norm_num
    rw [heq]
    exact hupper
  have hduration : v - u ≤ (3 * β / 4) * r ^ 2 := by
    dsimp only [u]
    linarith only [hshort]
  have hfull : T - u ≤ 3 * β⁻¹ * r ^ 2 := by
    dsimp only [u]
    nlinarith only [hupper, hβr_le, hβr]
  exact ⟨⟨div_pos hβ.1 (by norm_num), by linarith only [hβ.2]⟩, huw, huv, hσ, hΔ, hband,
    hshort', hratio, hratio_upper, hterminal, hduration, hfull⟩

/-- A nonempty common band at positive radius forces β≤1. -/
theorem distanceExpansion_beta_le_one {T₀ T₁ t β r : ℝ}
    (hβ : 0 < β) (hr : 0 < r)
    (ht : t ∈ Icc (min T₀ T₁ - β⁻¹ * r ^ 2) (min T₀ T₁ - β * r ^ 2)) :
    β ≤ 1 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hh : β * r ^ 2 ≤ β⁻¹ * r ^ 2 := by linarith only [ht.1, ht.2]
  by_contra hnot
  have hlarge : 1 < β := lt_of_not_ge hnot
  have hinv : β⁻¹ < 1 := (inv_lt_one₀ hβ).mpr hlarge
  nlinarith only [hh, hr2, hlarge, hinv]

/-- The original slab and uniform smallness condition place every common-band
comparison time inside the kernel slab and strictly before both terminal poles. -/
theorem distanceExpansion_time_valid {a T₀ T₁ t δ β r : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hr : 0 < r) (hsmall : δ ≤ β / 8)
    (ha : a ≤ splittingStart T₀ δ r) (hsep : |T₀ - T₁| ≤ β⁻¹ * r ^ 2)
    (ht : t ∈ Icc (min T₀ T₁ - β⁻¹ * r ^ 2) (min T₀ T₁ - β * r ^ 2)) :
    a ≤ t ∧ t < T₀ ∧ t < T₁ := by
  have hgap := distanceExpansion_terminal_gap_bounds hβ hsep ht
  have hpos : 0 < β * r ^ 2 := mul_pos hβ (sq_pos_of_pos hr)
  have hinv : 2 * β⁻¹ ≤ δ⁻¹ := by
    have hh : (β / 2)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith only [hsmall, hβ])
    convert hh using 1
    ring
  have hh := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
  dsimp only [splittingStart] at ha
  exact ⟨by linarith only [ha, hgap.1.2, hh],
    by linarith only [hgap.1.1, hpos], by linarith only [hgap.2.1, hpos]⟩

end RicciFlow.Bamler.Structure
