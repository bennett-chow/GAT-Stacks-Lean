/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The angle of a flying wing

Compare derivatives, arclength quotients and distance quotients on
either half of the fixed geodesic. Then determine the limiting
potential from its properties on a plane sector. The passage from
the soliton to those properties is geometric input.
-/

open Real Set Filter Topology

namespace RicciFlow.Geometry.WingLimit

variable {G w D R : ℝ → ℝ} {v ρ : ℝ}

-- BEGIN READER derivative_limit
theorem derivative_limit (hr : Tendsto R atTop (𝓝 ρ))
    (he : ∀ s, 0 < s → w s ^ 2 = 1 - R s) (hp : ∀ s, 0 < s → 0 < w s) :
    Tendsto w atTop (𝓝 (√(1 - ρ))) := by
  apply (hr.const_sub 1).sqrt.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [← he s hs, sqrt_sq (hp s hs).le]
-- END READER derivative_limit

-- BEGIN READER along_axis
theorem along_axis (hd : ∀ s, 0 < s → HasDerivAt G (w s) s)
    (hw : Tendsto w atTop (𝓝 v)) (hu : ∀ s, 0 < s → G s ≤ s * w s) :
    Tendsto (fun s => G s / s) atTop (𝓝 v) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hab, hb⟩ := exists_between ha
    obtain ⟨u, hu'⟩ := eventually_atTop.1 (hw.eventually (lt_mem_nhds hb))
    let t := max u 1
    have ht : 0 < t := zero_lt_one.trans_le (le_max_right u 1)
    have hlim : Tendsto (fun s => (G t - b * t) / s + b) atTop (𝓝 b) := by
      have hi : Tendsto (fun s : ℝ => s) atTop atTop := tendsto_id
      simpa using (hi.const_div_atTop (G t - b * t)).add_const b
    filter_upwards [hlim.eventually (lt_mem_nhds hab), eventually_gt_atTop t] with s hs hts
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope G w hts
      (fun y hy => (hd y (ht.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hd y (ht.trans hy.1))
    have hx' : b < w x := hu' x ((le_max_left _ _).trans hx.1.le)
    rw [he, lt_div_iff₀ (sub_pos.mpr hts)] at hx'
    refine lt_trans hs ?_
    have hs' := ht.trans hts
    change (G t - b * t) / s + b < G s / s
    field_simp
    linarith
  intro b hb
  filter_upwards [hw.eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with s hs hs'
  exact lt_of_le_of_lt ((div_le_iff₀ hs').mpr (by rw [mul_comm]; exact hu s hs')) hs
-- END READER along_axis

-- BEGIN READER distance_ratio
theorem distance_ratio (hd : ∀ s, 0 < s → HasDerivAt G (w s) s)
    (hw : Tendsto w atTop (𝓝 v)) (hv : 0 < v)
    (hp : ∀ s, 0 < s → 0 < w s)
    (hD : ∀ s, 0 < s → 0 < D s ∧ D s ≤ s ∧ G s ≤ D s * w s) :
    Tendsto (fun s => D s / s) atTop (𝓝 1) ∧
    Tendsto (fun s => G s / D s) atTop (𝓝 v) := by
  have hG := along_axis hd hw fun s hs => (hD s hs).2.2.trans
    (mul_le_mul_of_nonneg_right (hD s hs).2.1 (hp s hs).le)
  have hlow := hG.div hw hv.ne'
  rw [div_self hv.ne'] at hlow
  have hlim : Tendsto (fun s => D s / s) atTop (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [hlow.eventually (lt_mem_nhds ha), eventually_gt_atTop 0] with s hs hs'
      refine lt_of_lt_of_le hs ?_
      change G s / s / w s ≤ D s / s
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (hp s hs')).mpr (hD s hs').2.2) hs'.le
    intro b hb
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact ((div_le_one hs).mpr (hD s hs).2.1).trans_lt hb
  refine ⟨hlim, ?_⟩
  have hh := hG.div hlim one_ne_zero
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  exact div_div_div_cancel_right₀ hs.ne' _ _
-- END READER distance_ratio

def InSector (c d x y : ℝ) : Prop :=
  ∃ t u : ℝ, 0 ≤ t ∧ u ∈ Icc (0 : ℝ) 1 ∧
    x = t * c ∧ y = t * ((1 - u) * d + u * (-d))

structure Sector (P : ℝ → ℝ → ℝ) (c d v : ℝ) : Prop where
  top : P c d = v
  bottom : P c (-d) = v
  chord : ∀ u ∈ Icc (0 : ℝ) 1,
    P c ((1 - u) * d + u * (-d)) = (1 - u) * P c d + u * P c (-d)
  scale : ∀ t, 0 ≤ t → ∀ x y, InSector c d x y → P (t * x) (t * y) = t * P x y
  upper : P 1 0 ≤ 1
  rise : ∃ x y x' y' l : ℝ, InSector c d x y ∧ InSector c d x' y' ∧
    0 < l ∧ x' - x ≤ l ∧ l ≤ P x' y' - P x y

variable {P : ℝ → ℝ → ℝ} {c d α : ℝ}

-- BEGIN READER linear_on_sector
theorem linear_on_sector (h : Sector P c d v) (hc : 0 < c)
    {x y : ℝ} (hz : InSector c d x y) : P x y = v / c * x := by
  obtain ⟨t, u, ht, hu, rfl, rfl⟩ := hz
  have he : InSector c d c ((1 - u) * d + u * (-d)) :=
    ⟨1, u, zero_le_one, hu, (one_mul _).symm, (one_mul _).symm⟩
  rw [h.scale t ht _ _ he, h.chord u hu, h.top, h.bottom]
  field_simp
  ring
-- END READER linear_on_sector

-- BEGIN READER force_slope
theorem force_slope (h : Sector P c d v) (hc : 0 < c) (hv : 0 < v) : v = c := by
  have hmid : InSector c d 1 0 := by
    refine ⟨1 / c, 1 / 2, by positivity, by constructor <;> norm_num, ?_, ?_⟩
    · field_simp
    ring
  have hh := h.upper
  rw [linear_on_sector h hc hmid, mul_one, div_le_one hc] at hh
  obtain ⟨x, y, x', y', l, h₁, h₂, hl, hx, hp⟩ := h.rise
  rw [linear_on_sector h hc h₁, linear_on_sector h hc h₂, ← mul_sub] at hp
  have ha := hp.trans (mul_le_mul_of_nonneg_left hx (div_pos hv hc).le)
  have hb : 1 ≤ v / c := le_of_mul_le_mul_right (by rw [one_mul]; exact ha) hl
  exact le_antisymm hh ((one_le_div hc).mp hb)
-- END READER force_slope

-- BEGIN READER angle
theorem angle (h : Sector P (cos (α / 2)) (sin (α / 2)) v)
    (hα : 0 ≤ α) (ha : α < π) (hv : 0 < v) (he : v ^ 2 = 1 - ρ) :
    v = cos (α / 2) ∧ ρ = sin (α / 2) ^ 2 := by
  have hc := cos_pos_of_mem_Ioo (x := α / 2) ⟨by linarith [pi_pos], by linarith⟩
  have hv' := force_slope h hc hv
  refine ⟨hv', ?_⟩
  rw [hv'] at he
  linarith [sin_sq_add_cos_sq (α / 2)]
-- END READER angle

-- BEGIN READER recover_angle
theorem recover_angle (hα : 0 ≤ α) (ha : α ≤ π) (he : ρ = sin (α / 2) ^ 2) :
    2 * arcsin (√ρ) = α := by
  have hp := sin_nonneg_of_nonneg_of_le_pi (x := α / 2) (by linarith) (by linarith)
  rw [he, sqrt_sq hp, arcsin_sin (by linarith [pi_pos]) (by linarith)]
  ring
-- END READER recover_angle

-- BEGIN READER endpoint_values
theorem endpoint_values : sin ((0 : ℝ) / 2) ^ 2 = 0 ∧ sin (π / 2) ^ 2 = 1 := by
  simp
-- END READER endpoint_values

end RicciFlow.Geometry.WingLimit
