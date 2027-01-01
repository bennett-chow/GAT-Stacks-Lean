/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! # Selecting radii for improvement on the shrinking cylinder

This is the scale selection in the proof of Zhao–Zhu, Theorem 4.3, and
Law, Proposition 3.5. Scale the nonnegative error by a slower power. Even if it
vanishes at some levels or has no continuity in the level, it cannot increase
strictly at every step of an expanding geometric sequence while tending to zero. -/

open Filter Set Topology

namespace BryantLaw

/-- A nonnegative function tending to zero decreases across arbitrarily late
pairs of levels having any fixed ratio strictly between zero and one. -/
theorem frequently_le_at_dilated_radius {u : ℝ → ℝ} (hpos : ∀ᶠ r in atTop, 0 ≤ u r)
    (hu : Tendsto u atTop (𝓝 0)) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃ᶠ r in atTop, u r ≤ u (τ * r) := by
  by_contra h
  obtain ⟨R, hR⟩ := eventually_atTop.mp (not_frequently.mp h)
  obtain ⟨S, hS⟩ := eventually_atTop.mp hpos
  let a := max 1 (max R S)
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left ..)
  have haR : R ≤ a := (le_max_left R S).trans (le_max_right ..)
  have haS : S ≤ a := (le_max_right R S).trans (le_max_right ..)
  let x := fun n : ℕ => a * (τ⁻¹) ^ n
  have hk : 1 < τ⁻¹ := (one_lt_inv₀ hτ).mpr hτ'
  have hxa (n : ℕ) : a ≤ x n := by
    dsimp [x]
    exact le_mul_of_one_le_right ha.le (one_le_pow₀ hk.le)
  have hx (n : ℕ) : τ * x (n + 1) = x n := by
    dsimp [x]
    rw [pow_succ]
    field_simp
  have hg : StrictMono (fun n => u (x n)) := strictMono_nat_of_lt_succ fun n => by
    simpa only [← hx n] using lt_of_not_ge (hR _ (haR.trans (hxa (n + 1))))
  have hlim : Tendsto x atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hk).const_mul_atTop ha
  have h₁ : 0 < u (x 1) := (hS _ (haS.trans (hxa 0))).trans_lt (hg (by decide : 0 < 1))
  exact h₁.not_ge (ge_of_tendsto (hu.comp hlim)
    ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => hg.monotone hn))

/-- The minimizing error `A` in the annular argument has arbitrarily large good
radii. The conclusion allows zeros and does not divide by `A r`. -/
theorem frequently_power_improving_radii {A : ℝ → ℝ} {α β C τ : ℝ}
    (hαβ : α < β) (hτ : 0 < τ) (hτ' : τ < 1)
    (hA : ∀ᶠ r in atTop, 0 ≤ A r ∧ A r ≤ C * r ^ (-β)) :
    ∃ᶠ r in atTop, A r ≤ τ ^ α * A (τ * r) := by
  let u := fun r => r ^ α * A r
  have hpos : ∀ᶠ r in atTop, 0 ≤ u r := by
    filter_upwards [hA, eventually_gt_atTop (0 : ℝ)] with r hr hr₀
    exact mul_nonneg (Real.rpow_nonneg hr₀.le _) hr.1
  have hub : ∀ᶠ r in atTop, u r ≤ C * r ^ (-(β - α)) := by
    filter_upwards [hA, eventually_gt_atTop (0 : ℝ)] with r hr hr₀
    have he : -(β - α) = α + -β := by ring
    rw [he, Real.rpow_add hr₀]
    calc u r ≤ r ^ α * (C * r ^ (-β)) := mul_le_mul_of_nonneg_left hr.2
            (Real.rpow_nonneg hr₀.le _)
         _ = _ := by ring
  have hu : Tendsto u atTop (𝓝 0) := by
    apply squeeze_zero' hpos hub
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hαβ)).const_mul C
  apply ((frequently_le_at_dilated_radius hpos hu hτ hτ').and_eventually
    (eventually_gt_atTop (0 : ℝ))).mono
  rintro r ⟨hg, hr⟩
  have hp : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  apply (le_of_mul_le_mul_left _ hp)
  change r ^ α * A r ≤ (τ * r) ^ α * A (τ * r) at hg
  rwa [Real.mul_rpow hτ.le hr.le, mul_comm (τ ^ α), mul_assoc] at hg

end BryantLaw
