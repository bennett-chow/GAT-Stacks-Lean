/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two boundary values, one surviving trace

The two examples on [0,1] have v' = a v, where v = z' and a = ±r.
Continuity at the endpoints is required of z alone.
-/

open Real Set Filter Topology

namespace RicciFlow.Geometry.DriftPair

noncomputable def z (a t : ℝ) : ℝ := (exp (a * t) - 1) / (exp a - 1)

noncomputable def v (a t : ℝ) : ℝ := exp (a * t) * a / (exp a - 1)

structure Problem (a : ℝ) (u w : ℝ → ℝ) : Prop where
  left : u 0 = 0
  right : u 1 = 1
  cont : ContinuousOn u (Icc 0 1)
  slope : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (w t) t
  equation : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w (a * w t) t

variable {a r t : ℝ}

private theorem denom (ha : a ≠ 0) : exp a - 1 ≠ 0 := by
  rw [sub_ne_zero]
  exact fun h => ha (exp_injective (h.trans exp_zero.symm))

private theorem d_exp (a t : ℝ) : HasDerivAt (fun s => exp (a * s)) (exp (a * t) * a) t := by
  simpa using ((hasDerivAt_id' t).const_mul a).exp

-- BEGIN READER solution
theorem solution (ha : a ≠ 0) : Problem a (z a) (v a) := by
  have hz (t : ℝ) : HasDerivAt (z a) (v a t) t :=
    ((d_exp a t).sub_const 1).div_const _
  refine ⟨by simp [z], by simp [z, div_self (denom ha)],
    (continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt).continuousOn,
    fun t _ => hz t, fun t _ => ?_⟩
  unfold v
  convert ((d_exp a t).mul_const a).div_const (exp a - 1) using 1
  ring
-- END READER solution

private theorem const_aux (f : ℝ → ℝ) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hxy : x < y)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 t) : f x = f y := by
  have hh : ContinuousOn f (Icc x y) :=
    fun t ht => (hd t ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩).continuousAt.continuousWithinAt
  obtain ⟨s, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hxy hh
    fun t ht => hd t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right
    (sub_ne_zero.mpr hxy.ne'))).symm

-- BEGIN READER unique
theorem unique {u w : ℝ → ℝ} (ha : a ≠ 0) (h : Problem a u w) (ht : t ∈ Icc (0 : ℝ) 1) :
    u t = z a t := by
  let k := solution ha
  have hc := h.cont.sub k.cont
  have hd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) := (h.slope s hs).sub (k.slope s hs)
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (u - z a) (w - v a) zero_lt_one hc hd
  simp only [Pi.sub_apply, h.right, h.left, k.left, k.right, sub_self, zero_div] at he
  let f := fun x => (w x - v a x) * exp (-a * x)
  have df (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt f 0 x := by
    unfold f
    convert ((h.equation x hx).sub (k.equation x hx)).mul (d_exp (-a) x) using 1
    rw [Pi.sub_apply]
    ring
  have hw (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : w y - v a y = 0 := by
    have heq : f y = f s := by
      rcases lt_trichotomy y s with hl | hl | hl
      · exact const_aux f hy hs hl df
      · rw [hl]
      exact (const_aux f hs hy hl df).symm
    unfold f at heq
    rw [he, zero_mul] at heq
    exact (mul_eq_zero.mp heq).resolve_right (exp_pos _).ne'
  rcases ht.1.eq_or_lt with hl | hl
  · rw [← hl, h.left, k.left]
  obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope (u - z a) (w - v a) hl
    (hc.mono (Icc_subset_Icc_right ht.2))
    fun x hx => hd x ⟨hx.1, hx.2.trans_le ht.2⟩
  rw [Pi.sub_apply, hw y ⟨hy.1, hy.2.trans_le ht.2⟩, Pi.sub_apply, Pi.sub_apply,
    h.left, k.left, sub_self, sub_zero, sub_zero] at hy'
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hy'.symm).resolve_right hl.ne')
-- END READER unique

-- BEGIN READER plus_formula
theorem plus_formula (r t : ℝ) : z (-r) t = (1 - exp (-(r * t))) / (1 - exp (-r)) := by
  rw [z, neg_mul, ← neg_sub (exp (-(r * t))), ← neg_sub (exp (-r)), neg_div_neg_eq]
-- END READER plus_formula

-- BEGIN READER reflect
theorem reflect (hr : 0 < r) (t : ℝ) : z r t = 1 - z (-r) (1 - t) := by
  have h := denom hr.ne'
  rw [plus_formula, z, exp_neg r, show -(r * (1 - t)) = r * t - r by ring, exp_sub]
  have hr' := (exp_pos r).ne'
  have he : 1 - (exp r)⁻¹ = (exp r - 1) / exp r := by field_simp
  rw [he]
  field_simp
  ring
-- END READER reflect

-- BEGIN READER right_trace
theorem right_trace (ht : 0 < t) : Tendsto (fun r => z (-r) t) atTop (𝓝 1) := by
  have h := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_mul_const_atTop_of_pos ht).mpr tendsto_id)
  have he := (h.const_sub 1).div (tendsto_exp_neg_atTop_nhds_zero.const_sub 1) (by norm_num)
  simp only [sub_zero, div_one] at he
  apply he.congr
  intro r
  exact (plus_formula r t).symm
-- END READER right_trace

-- BEGIN READER left_trace
theorem left_trace (ht : t < 1) : Tendsto (fun r => z r t) atTop (𝓝 0) := by
  have h := (right_trace (sub_pos.mpr ht)).const_sub 1
  rw [sub_self] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun _ hr => (reflect hr t).symm)
-- END READER left_trace

-- BEGIN READER moving_left
theorem moving_left (s : ℝ) :
    Tendsto (fun r => z (-r) (s / r)) atTop (𝓝 (1 - exp (-s))) := by
  have h₀ : Tendsto (fun _ : ℝ => 1 - exp (-s)) atTop (𝓝 (1 - exp (-s))) := tendsto_const_nhds
  have h := h₀.div
    (tendsto_exp_neg_atTop_nhds_zero.const_sub 1) (by norm_num)
  rw [sub_zero, div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [plus_formula, mul_div_cancel₀ s hr.ne']
  rfl
-- END READER moving_left

-- BEGIN READER moving_right
theorem moving_right (s : ℝ) :
    Tendsto (fun r => z r (1 - s / r)) atTop (𝓝 (exp (-s))) := by
  have h := (moving_left s).const_sub 1
  rw [sub_sub_cancel] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [reflect hr, sub_sub_cancel]
-- END READER moving_right

end RicciFlow.Geometry.DriftPair
