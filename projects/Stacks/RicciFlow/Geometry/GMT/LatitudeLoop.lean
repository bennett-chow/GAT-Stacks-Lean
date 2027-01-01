/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A shortening latitude on a shrinking sphere: the calculus

Source: DG Stacks, *Geometric Measure Theory · A shortening loop on a shrinking sphere*
(`geometric-measure-theory/latitude-loop.html`).

The round factor of `S² × S¹` with `g(t) = (1 - 2t) g_{S²(1)} + g_{S¹}` is drawn as a sphere of
radius `R(t) = √(1 - 2t)`. A latitude at polar angle `θ` moves by curve shortening exactly when
`θ' = -cot θ / R²` (the page derives this from the Christoffel symbol `Γ^θ_{φφ}`). We check the
calculus that follows:

* `height_conserved`: along a solution of `θ' = -cot θ / (1 - 2t)` with `sin θ ≠ 0`, the drawn
  height `R cos θ` has derivative `0` at each such time;
* `lifetime_iff`: `|h| < R(t)` exactly when `t < T* = (1 - h²)/2`;
* `angle_solution`: conversely, for `t < T*`, `θ(t) = arccos(h / R(t))` solves
  `θ' = -cot θ / (1 - 2t)`;
* `radius_solution`: the drawn radius `r(t) = √(1 - 2t - h²)` satisfies `r' = -1/r`, and
  `R sin θ = r` for that `θ`;
* `length_rate`, `loss_shares`: `(2πr/a)(1 + cot²θ) = 2π/r` when `r = R sin θ`, `a = R²`; and
  the algebraic identities `r²/a = sin²θ`, `cos²θ = h²/a` (`h = R cos θ`), `sin²θ + cos²θ = 1`
  used to read the shares (the quotients of each loss by `2π/r` are not formed here);
* `fixed_angle_rate`: a latitude held at fixed `θ₀` would have `-sin θ₀ / R = -1/(R sin θ₀)` only
  when `sin² θ₀ = 1`.

Not proved here: the Ricci flow of the product, the Christoffel symbol and the curvature vector of a
latitude, the length formula `L' = -∫ Ric(T, T) ds - ∫ |∇_T T|² ds`, uniqueness of the shortening
latitude (so that it is the `arccos` solution), constancy of the height on an interval, the
derivative `-sin θ₀ / R` of a fixed-angle radius, the limits of the shares, and the least
filling area.
-/

namespace RicciFlow.Geometry.GMT.LatitudeLoop

/-- Along `θ' = -cot θ / (1 - 2t)`, the drawn height `√(1 - 2t) cos θ` has derivative `0` at `t`. -/
theorem height_conserved {θ : ℝ → ℝ} {t : ℝ} (ht : t < 1 / 2) (hsin : Real.sin (θ t) ≠ 0)
    (hθ : HasDerivAt θ (-(Real.cos (θ t) / Real.sin (θ t)) / (1 - 2 * t)) t) :
    HasDerivAt (fun τ : ℝ => Real.sqrt (1 - 2 * τ) * Real.cos (θ τ)) 0 t := by
  have hR : 0 < 1 - 2 * t := by linarith
  have h1 : HasDerivAt (fun τ : ℝ => 1 - 2 * τ) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  have hc := (Real.hasDerivAt_cos (θ t)).comp t hθ
  refine ((h1.sqrt hR.ne').mul hc).congr_deriv ?_
  have hx := Real.sq_sqrt hR.le
  have hxp := Real.sqrt_pos.2 hR
  generalize Real.sqrt (1 - 2 * t) = x at hx hxp ⊢
  simp only [Function.comp_apply]
  rw [← hx]
  field_simp
  ring

/-- The latitude at height `h` survives, `|h| < √(1 - 2t)`, exactly when `t < (1 - h²)/2`. -/
theorem lifetime_iff (h t : ℝ) :
    |h| < Real.sqrt (1 - 2 * t) ↔ t < (1 - h ^ 2) / 2 := by
  rw [Real.lt_sqrt (abs_nonneg h), sq_abs]
  constructor <;> intro <;> linarith

/-- For `t < (1 - h²)/2`, `θ = arccos (h / √(1 - 2t))` solves `θ' = -cot θ / (1 - 2t)`. -/
theorem angle_solution {h t : ℝ} (ht : t < (1 - h ^ 2) / 2) :
    HasDerivAt (fun τ : ℝ => Real.arccos (h / Real.sqrt (1 - 2 * τ)))
      (-(Real.cos (Real.arccos (h / Real.sqrt (1 - 2 * t))) /
          Real.sin (Real.arccos (h / Real.sqrt (1 - 2 * t)))) / (1 - 2 * t)) t := by
  have hR : 0 < 1 - 2 * t := by nlinarith [sq_nonneg h]
  have hlt := (lifetime_iff h t).2 ht
  have hRp := Real.sqrt_pos.2 hR
  have h1 : HasDerivAt (fun τ : ℝ => 1 - 2 * τ) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
  have hd := (hasDerivAt_const t h).div (h1.sqrt hR.ne') hRp.ne'
  have hxa : |h / Real.sqrt (1 - 2 * t)| < 1 := by
    rw [abs_div, abs_of_pos hRp, div_lt_one hRp]; exact hlt
  rw [abs_lt] at hxa
  have ha := (Real.hasDerivAt_arccos (ne_of_gt hxa.1) (ne_of_lt hxa.2)).comp t hd
  refine ha.congr_deriv ?_
  rw [Real.cos_arccos hxa.1.le hxa.2.le, Real.sin_arccos]
  have hs : 0 < 1 - (h / Real.sqrt (1 - 2 * t)) ^ 2 := by nlinarith
  have hsq := Real.sq_sqrt hs.le
  have hsp := Real.sqrt_pos.2 hs
  generalize Real.sqrt (1 - (h / Real.sqrt (1 - 2 * t)) ^ 2) = s at hsq hsp ⊢
  have hx := Real.sq_sqrt hR.le
  generalize Real.sqrt (1 - 2 * t) = x at hx hRp ⊢
  rw [← hx]
  field_simp
  ring

/-- The drawn radius `r = √(1 - 2t - h²)` has `r' = -1/r` and equals `R sin θ`. -/
theorem radius_solution {h t : ℝ} (ht : t < (1 - h ^ 2) / 2) :
    HasDerivAt (fun τ : ℝ => Real.sqrt (1 - 2 * τ - h ^ 2))
        (-1 / Real.sqrt (1 - 2 * t - h ^ 2)) t ∧
      Real.sqrt (1 - 2 * t) * Real.sin (Real.arccos (h / Real.sqrt (1 - 2 * t))) =
        Real.sqrt (1 - 2 * t - h ^ 2) := by
  have hR : 0 < 1 - 2 * t := by nlinarith [sq_nonneg h]
  have hr : 0 < 1 - 2 * t - h ^ 2 := by linarith
  have hRp := Real.sqrt_pos.2 hR
  constructor
  · have h1 : HasDerivAt (fun τ : ℝ => 1 - 2 * τ - h ^ 2) (-2) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).const_sub 1).sub_const (h ^ 2)
    convert h1.sqrt hr.ne' using 1
    have := (Real.sqrt_pos.2 hr).ne'
    field_simp
  · rw [Real.sin_arccos]
    have e : Real.sqrt (1 - 2 * t) * Real.sqrt (1 - (h / Real.sqrt (1 - 2 * t)) ^ 2) =
        Real.sqrt (Real.sqrt (1 - 2 * t) ^ 2 * (1 - (h / Real.sqrt (1 - 2 * t)) ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hRp.le]
    rw [e]
    congr 1
    rw [mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hRp.ne'),
      Real.sq_sqrt hR.le]

/-- Rate identity `(2π r / R²)(1 + cot² θ) = 2π / r` for `r = R sin θ`. -/
theorem length_rate {R θ : ℝ} (hR : 0 < R) (hsin : Real.sin θ ≠ 0) :
    2 * Real.pi * (R * Real.sin θ) / R ^ 2 * (1 + (Real.cos θ / Real.sin θ) ^ 2) =
      2 * Real.pi / (R * Real.sin θ) := by
  have := Real.sin_sq_add_cos_sq θ
  field_simp
  linear_combination this

/-- The identities `r²/R² = sin² θ`, `cos² θ = h²/R²` (`r = R sin θ`, `h = R cos θ`), sum `1`. -/
theorem loss_shares {R θ : ℝ} (hR : 0 < R) :
    (R * Real.sin θ) ^ 2 / R ^ 2 = Real.sin θ ^ 2 ∧
      Real.cos θ ^ 2 = (R * Real.cos θ) ^ 2 / R ^ 2 ∧
      Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := by
  refine ⟨?_, ?_, Real.sin_sq_add_cos_sq θ⟩ <;> field_simp

/-- A latitude at fixed `θ₀` has the shortening rate only when `sin² θ₀ = 1`. -/
theorem fixed_angle_rate {R θ₀ : ℝ} (hR : 0 < R) (hsin : Real.sin θ₀ ≠ 0) :
    -Real.sin θ₀ / R = -1 / (R * Real.sin θ₀) ↔ Real.sin θ₀ ^ 2 = 1 := by
  rw [div_eq_div_iff hR.ne' (mul_ne_zero hR.ne' hsin)]
  constructor
  · intro e
    have : R * (Real.sin θ₀ ^ 2 - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hR.ne'
    · linarith
  · intro e
    linear_combination (-R) * e

end RicciFlow.Geometry.GMT.LatitudeLoop
