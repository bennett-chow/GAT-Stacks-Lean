/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.Geometry.Metric.RicciSoliton.QuadraticDensity

/-! # Removing a fixed weight from the Gaussian limits

The signed estimate gives the limit of the Gaussian integral `F` of a fixed weight.
We want the Gaussian limits of scalar curvature `R` and of volume `Z`. The error `D`
is controlled by Cauchy–Schwarz, `D² ≤ Z P`, and this bound contains the unknown
volume `Z`. The coarse mass bound `Z ≤ C (F + P)` breaks the circle: divided by `t` it gives
`Z / t ≤ U := C (F / t + P / t)`, and `U → CL` is known before anything about `Z`.
Squeezing `(D / t)² ≤ U · (P / t)` and `Z / t² ≤ U / t` gives `D / t → 0` and
`Z / t² → 0`. Then `R / t → 2L`, and the trace identity gives `Z / t → 2L`.

The functions are abstract real functions of the scale `t`. The geometric lower bound,
the construction of the weight, the integral inequalities and the trace identity are
inputs from the text. Nothing here concerns geodesic balls.
-/

namespace RicciFlow.Geometry.QuadraticDensity

open Filter
open scoped Topology

/-- From the limit `F(t)/t → L` of a fixed weight, a vanishing loss `P(t)/t → 0`, the
coarse mass bound, the Cauchy–Schwarz bound on the discrepancy `D` and the signed
decomposition of `R/2`, together with the trace identity, both Gaussian densities
converge: `R(t)/t → 2L` and `Z(t)/t → 2L`. The limit `L` may be zero, and the
proof does not use the hypothesis `0 < C`. -/
-- BEGIN READER fixed_weight_gaussian
theorem fixed_weight_gaussian (Z R F P D : ℝ → ℝ) (C L : ℝ) (_hC : 0 < C)
    (hF : Tendsto (fun t => F t / t) atTop (𝓝 L))
    (hP : Tendsto (fun t => P t / t) atTop (𝓝 0))
    (hb : ∀ᶠ t in atTop, 0 ≤ Z t ∧ 0 ≤ P t ∧ Z t ≤ C * (F t + P t) ∧
      (D t) ^ 2 ≤ Z t * P t ∧ |R t / 2 - F t - D t| ≤ C * P t)
    (hd : ∀ᶠ t in atTop, HasDerivAt Z ((2 * Z t - (1 - t⁻¹) * R t) / t) t) :
    Tendsto (fun t => R t / t) atTop (𝓝 (2 * L)) ∧
    Tendsto (fun t => Z t / t) atTop (𝓝 (2 * L)) := by
  -- Step 1. The coarse bound, normalized: `Z / t ≤ U` with `U → CL`. No limit of `Z` is used.
  set U : ℝ → ℝ := fun t => C * (F t / t + P t / t) with hUdef
  have hU : Tendsto U atTop (𝓝 (C * L)) := by
    simpa using (hF.add hP).const_mul C
  have hZU : ∀ᶠ t in atTop, Z t / t ≤ U t := by
    filter_upwards [hb, eventually_gt_atTop 0] with t ⟨_, _, hm, _, _⟩ ht
    calc Z t / t ≤ C * (F t + P t) / t := div_le_div_of_nonneg_right hm ht.le
      _ = U t := by simp only [hUdef]; ring
  -- Step 2. `(D/t)² ≤ U · (P/t) → CL · 0 = 0`, so `D/t → 0`, even when `L = 0`.
  have hD : Tendsto (fun t => D t / t) atTop (𝓝 0) := by
    have hUp : Tendsto (fun t => √(U t * (P t / t))) atTop (𝓝 0) := by
      simpa using (hU.mul hP).sqrt
    apply squeeze_zero_norm' _ hUp
    filter_upwards [hb, eventually_gt_atTop 0, hZU] with t ⟨_, hp, _, hsq, _⟩ ht hz
    have hsq' : (D t / t) ^ 2 ≤ U t * (P t / t) := by
      calc (D t / t) ^ 2 = D t ^ 2 / t ^ 2 := div_pow _ _ _
        _ ≤ Z t * P t / t ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg t)
        _ = Z t / t * (P t / t) := by field_simp
        _ ≤ U t * (P t / t) := mul_le_mul_of_nonneg_right hz (div_nonneg hp ht.le)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq'
  -- Step 3. The signed decomposition gives the scalar limit; the factor 2 is from `S/2`.
  have he : Tendsto (fun t => R t / t / 2 - F t / t - D t / t) atTop (𝓝 0) := by
    have hCP : Tendsto (fun t => C * (P t / t)) atTop (𝓝 0) := by
      simpa using hP.const_mul C
    apply squeeze_zero_norm' _ hCP
    filter_upwards [hb, eventually_gt_atTop 0] with t ⟨_, _, _, _, hs⟩ ht
    have hrw : R t / t / 2 - F t / t - D t / t = (R t / 2 - F t - D t) / t := by ring
    rw [Real.norm_eq_abs, hrw, abs_div, abs_of_pos ht, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hs ht.le
  have hR : Tendsto (fun t => R t / t) atTop (𝓝 (2 * L)) := by
    have h := ((he.add hF).add hD).const_mul 2
    rw [zero_add, add_zero] at h
    exact h.congr fun t => by ring
  -- Step 4. `0 ≤ Z / t² ≤ U / t → 0`, so the trace identity recovers volume.
  have hZ2 : Tendsto (fun t => Z t / t ^ 2) atTop (𝓝 0) := by
    have hUt : Tendsto (fun t => U t * t⁻¹) atTop (𝓝 0) := by
      simpa using hU.mul tendsto_inv_atTop_zero
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUt
    · filter_upwards [hb] with t ⟨hz, _⟩
      exact div_nonneg hz (sq_nonneg t)
    · filter_upwards [hZU, eventually_gt_atTop 0] with t h ht
      rw [sq, ← div_div, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right h ht.le
  exact ⟨hR, trace_limit hd hZ2 hR⟩
-- END READER fixed_weight_gaussian

end RicciFlow.Geometry.QuadraticDensity
