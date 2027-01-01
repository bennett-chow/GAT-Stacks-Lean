/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Scaling power-law asymptotic profiles -/

set_option autoImplicit false
open Filter
open scoped Topology

namespace RicciFlow.Analysis

/-- A fixed additive shift does not change a power-law asymptotic coefficient. -/
theorem tendsto_power_profile_add {V : ℝ → ℝ} {L : ℝ} (m : ℕ)
    (hV : Tendsto (fun r => V r / r ^ m) atTop (𝓝 L)) (C : ℝ) :
    Tendsto (fun r => V (r + C) / r ^ m) atTop (𝓝 L) := by
  have hp : Tendsto (fun r : ℝ => r + C) atTop atTop :=
    tendsto_atTop_add_const_right atTop C tendsto_id
  have hb : Tendsto (fun r : ℝ => 1 + C / r) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (show Tendsto (fun r : ℝ => 1 + C / r) atTop (𝓝 (1 + 0 : ℝ)) from
        tendsto_const_nhds.add (tendsto_id.const_div_atTop C))
  have hb' : Tendsto (fun r : ℝ => (r + C) / r) atTop (𝓝 (1 : ℝ)) := by
    apply hb.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp
  have hh : Tendsto (fun r => V (r + C) / (r + C) ^ m * ((r + C) / r) ^ m)
      atTop (𝓝 L) := by
    simpa only [one_pow, mul_one, Function.comp_apply] using (hV.comp hp).mul (hb'.pow m)
  apply hh.congr'
  filter_upwards [hp.eventually_gt_atTop 0] with r hr
  calc
    _ = V (r + C) / (r + C) ^ m * ((r + C) ^ m / r ^ m) :=
      congrArg (fun z => V (r + C) / (r + C) ^ m * z) (div_pow _ _ _)
    _ = _ := div_mul_div_cancel₀ (pow_ne_zero m (ne_of_gt hr))

/-- Additive radius shifts preserve the volume coefficient under the
quadratic height change `(r+C)^2/4`. The exponent `m=2` is the four-dimensional
shrinker case. -/
theorem tendsto_power_profile_shifted_square {V : ℝ → ℝ} {L : ℝ} (m : ℕ)
    (hV : Tendsto (fun s => V s / s ^ m) atTop (𝓝 L)) (C : ℝ) :
    Tendsto (fun r => V ((r + C) ^ 2 / 4) / r ^ (2 * m)) atTop (𝓝 (L / 4 ^ m)) := by
  let p : ℝ → ℝ := fun r => (r + C) ^ 2 / 4
  have hp : Tendsto p atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_atTop_add_const_right atTop C tendsto_id))
  have hb : Tendsto (fun r : ℝ => (1 + C / r) ^ 2 / 4) atTop (𝓝 (1 / 4 : ℝ)) := by
    have hsum : Tendsto (fun r : ℝ => 1 + C / r) atTop (𝓝 (1 + 0 : ℝ)) :=
      tendsto_const_nhds.add (tendsto_id.const_div_atTop C)
    simpa only [add_zero, one_pow] using (hsum.pow 2).div_const 4
  have hb' : Tendsto (fun r => p r / r ^ 2) atTop (𝓝 (1 / 4 : ℝ)) := by
    apply hb.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp [p]
    field_simp
  have hh : Tendsto (fun r => (V (p r) / (p r) ^ m) * (p r / r ^ 2) ^ m)
      atTop (𝓝 (L / 4 ^ m)) := by
    simpa only [div_pow, one_pow, mul_one_div, Function.comp_apply] using
      (hV.comp hp).mul (hb'.pow m)
  apply hh.congr'
  filter_upwards [hp.eventually_gt_atTop 0] with r hpr
  change V (p r) / (p r) ^ m * (p r / r ^ 2) ^ m = V (p r) / r ^ (2 * m)
  calc
    _ = V (p r) / (p r) ^ m * ((p r) ^ m / (r ^ 2) ^ m) :=
      congrArg (fun z => V (p r) / (p r) ^ m * z) (div_pow _ _ _)
    _ = V (p r) / (r ^ 2) ^ m := div_mul_div_cancel₀ (pow_ne_zero m (ne_of_gt hpr))
    _ = _ := by rw [pow_mul]

end RicciFlow.Analysis
