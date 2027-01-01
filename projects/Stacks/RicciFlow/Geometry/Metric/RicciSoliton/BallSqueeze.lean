/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # From sublevel limits to the quadratic coefficient of balls

Fix a nonnegative function `H` on the shrinker (`H = 1` or `H = S`). Write
`A(T) = ∫_{f < T} H dV` and `B(T) = ∫_{f ≤ T} H dV` for its integrals over the strict and
closed sublevels of the potential, and `V(r) = ∫_{B(o,r)} H dV` for its integral over the
open metric ball. The Laplace-transform argument gives `A(T)/T → Λ` and `B(T)/T → Λ`.
The potential estimate (2.2) gives, for `r > c`, the inclusions
`{f < (r - c)²/4} ⊂ B(o, r) ⊂ {f ≤ (r + c)²/4}`, and since `H ≥ 0` they give
`A((r - c)²/4) ≤ V(r) ≤ B((r + c)²/4)`.

Both thresholds divided by `r²` tend to `1/4`, so `V(r)/r² → Λ/4`. This is the step that
produces the factor `1/4` in `Θ₂ = Λ/4`. The functions here are abstract real functions;
the sublevel limits and the two inclusions are inputs from the text. The limit `Λ` may be
zero.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open Filter
open scoped Topology

/-- If `A(s)/s → Λ` and the threshold `s(r) = (r + a)²/4` is used, then `A(s(r))/r² → Λ/4`.
The shift `a` is arbitrary: `s(r)/r² = (1 + a/r)²/4 → 1/4`. -/
theorem shifted_threshold {A : ℝ → ℝ} {Λ : ℝ} (a : ℝ)
    (hA : Tendsto (fun T => A T / T) atTop (𝓝 Λ)) :
    Tendsto (fun r => A ((r + a) ^ 2 / 4) / r ^ 2) atTop (𝓝 (Λ / 4)) := by
  -- The threshold tends to infinity.
  have hs : Tendsto (fun r : ℝ => (r + a) ^ 2 / 4) atTop atTop := by
    have h1 : Tendsto (fun r : ℝ => r + a) atTop atTop := tendsto_atTop_add_const_right _ a
      tendsto_id
    exact ((tendsto_pow_atTop (two_ne_zero)).comp h1).atTop_div_const (by norm_num)
  -- The ratio of the threshold to `r²` tends to `1/4`.
  have hq : Tendsto (fun r : ℝ => (1 + a * r⁻¹) ^ 2 / 4) atTop (𝓝 (1 / 4)) := by
    have h0 : Tendsto (fun r : ℝ => (1 + a * r⁻¹) ^ 2 / 4) atTop (𝓝 ((1 + a * 0) ^ 2 / 4)) :=
      (((tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul a)).pow 2).div_const 4)
    simpa using h0
  have hprod := (hA.comp hs).mul hq
  rw [show Λ * (1 / 4) = Λ / 4 by ring] at hprod
  apply hprod.congr'
  -- Away from `r = 0` and `r = -a` the product is the desired quotient.
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (-a)] with r hr hra
  have hra' : r + a ≠ 0 := by linarith
  simp only [Function.comp_apply]
  field_simp

/-- **Ball squeeze.** If the integrals `A(T)`, `B(T)` of a weight over the strict and closed
sublevels `{f < T}`, `{f ≤ T}` both satisfy `A(T)/T → Λ`, `B(T)/T → Λ`, and the integral
`V(r)` over the ball of radius `r` is eventually trapped between `A((r - c)²/4)` and
`B((r + c)²/4)`, then `V(r)/r² → Λ/4`. -/
-- BEGIN READER ball_squeeze
theorem ball_squeeze {V A B : ℝ → ℝ} {Λ c : ℝ}
    (hA : Tendsto (fun T => A T / T) atTop (𝓝 Λ))
    (hB : Tendsto (fun T => B T / T) atTop (𝓝 Λ))
    (hV : ∀ᶠ r in atTop, A ((r - c) ^ 2 / 4) ≤ V r ∧ V r ≤ B ((r + c) ^ 2 / 4)) :
    Tendsto (fun r => V r / r ^ 2) atTop (𝓝 (Λ / 4)) := by
  -- Inner and outer bounds, each normalized by `r²`, have the same limit `Λ/4`.
  have hlo : Tendsto (fun r => A ((r - c) ^ 2 / 4) / r ^ 2) atTop (𝓝 (Λ / 4)) := by
    simpa only [sub_eq_add_neg] using shifted_threshold (-c) hA
  have hhi := shifted_threshold c hB
  -- Divide the two inequalities by `r² > 0` and squeeze.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hV, eventually_gt_atTop 0] with r h hr
    exact div_le_div_of_nonneg_right h.1 (by positivity)
  · filter_upwards [hV, eventually_gt_atTop 0] with r h hr
    exact div_le_div_of_nonneg_right h.2 (by positivity)
-- END READER ball_squeeze

end RicciFlow.Geometry.QuadraticDensity
