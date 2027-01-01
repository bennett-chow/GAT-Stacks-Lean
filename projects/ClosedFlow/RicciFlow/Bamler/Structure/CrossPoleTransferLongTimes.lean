/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CrossPoleTransferTimes

/-! # Time-gap estimates on an arbitrary backward-time interval -/

set_option autoImplicit false
noncomputable section
open Set

namespace RicciFlow.Bamler.Structure

/-- The same comparison time controls a longer backward band. Only the
upper time gap changes with its length; normalized pole and transport
ratios are controlled by the terminal separation. -/
theorem cross_pole_transfer_time_budgets_of_length {T U s σ θ β L : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (min (θ / 2) (1 / 4))) (hθ : 0 < θ) (hβ : 0 < β)
    (hgap : U - T ≤ β⁻¹) (hs : s ∈ Icc (T - L) (T - θ)) :
    let v := T - σ
    θ / 2 ≤ v - s ∧ v - s ≤ L ∧ s < v ∧ v < T ∧
      U - v ≤ (2 * (β⁻¹ + 1) / θ) * (v - s) ∧
      T - v ≤ (2 * σ / θ) * (v - s) ∧
      1 ≤ (2 / Real.sqrt θ) * Real.sqrt (v - s) := by
  let v := T - σ
  have hσθ := hσ.2.trans (min_le_left _ _)
  have hσ1 := hσ.2.trans (min_le_right _ _)
  have hhalf : θ / 2 ≤ v - s := by dsimp only [v]; linarith only [hs.2, hσθ]
  have hupper : v - s ≤ L := by dsimp only [v]; linarith only [hs.1, hσ.1]
  have hΔ : 0 < v - s := (div_pos hθ (by norm_num)).trans_le hhalf
  have hX : 0 < β⁻¹ + 1 := by positivity
  have hlate : U - v ≤ (2 * (β⁻¹ + 1) / θ) * (v - s) := by
    have hb : U - v ≤ β⁻¹ + 1 := by dsimp only [v]; linarith only [hgap, hσ1]
    have hm := mul_le_mul_of_nonneg_left hhalf hX.le
    refine hb.trans ?_
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hθ).mpr
    nlinarith only [hm]
  have hearly : T - v ≤ (2 * σ / θ) * (v - s) := by
    have hm := mul_le_mul_of_nonneg_left hhalf hσ.1.le
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hθ).mpr
    dsimp only [v] at hm ⊢
    nlinarith only [hm]
  have hsqrt : 1 ≤ (2 / Real.sqrt θ) * Real.sqrt (v - s) := by
    have hroot : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
    have h0 := Real.sqrt_nonneg (v - s)
    have h1 := Real.sq_sqrt hθ.le
    have h2 := Real.sq_sqrt hΔ.le
    have hh : Real.sqrt θ ≤ 2 * Real.sqrt (v - s) := by
      nlinarith only [hhalf, hroot, h0, h1, h2]
    rw [div_mul_eq_mul_div]
    exact (one_le_div hroot).mpr hh
  exact ⟨hhalf, hupper, sub_pos.mp hΔ, sub_lt_self T hσ.1, hlate, hearly, hsqrt⟩

end RicciFlow.Bamler.Structure
