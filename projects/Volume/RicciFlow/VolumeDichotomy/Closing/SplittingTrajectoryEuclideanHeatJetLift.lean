/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Uniform time jets give derivatives in the bounded-function norm -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy.Closing
variable {X : Type*} [TopologicalSpace X]

private theorem norm_sub_le_of_mem_segment {t h r : ℝ} (hr : r ∈ uIcc t (t + h)) :
    ‖r - t‖ ≤ ‖h‖ := by
  rcases le_total 0 h with hh | hh
  · rw [uIcc_of_le (by linarith)] at hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hh,
      abs_of_nonneg (by linarith [hr.1] : 0 ≤ r - t)]
    linarith [hr.2]
  · rw [uIcc_of_ge (by linarith)] at hr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hh,
      abs_of_nonpos (by linarith [hr.2] : r - t ≤ 0)]
    linarith [hr.1]

/-- A uniform local Lipschitz modulus of the actual pointwise derivative
upgrades pointwise differentiation to differentiation in the sup norm. -/
theorem bounded_heat_hasDerivAt_of_uniform_time_derivative_modulus
    (u du : ℝ → BoundedContinuousFunction X ℝ) {t δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hpoint : ∀ r : ℝ, ‖r - t‖ < δ → ∀ x,
      HasDerivAt (fun s => u s x) (du r x) r)
    (hmodulus : ∀ r : ℝ, ‖r - t‖ < δ → ∀ x,
      ‖du r x - du t x‖ ≤ C * ‖r - t‖) :
    HasDerivAt u (du t) t := by
  have hrem (h : ℝ) (hh : ‖h‖ < δ) :
      ‖u (t + h) - u t - h • du t‖ ≤ C * ‖h‖ ^ 2 := by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg hC (sq_nonneg _))).mpr
    intro x
    let g : ℝ → ℝ := fun r => u r x - u t x - (r - t) * du t x
    have hr (r : ℝ) (hr : r ∈ uIcc t (t + h)) : ‖r - t‖ < δ :=
      (norm_sub_le_of_mem_segment hr).trans_lt hh
    have hd (r : ℝ) (hr' : r ∈ uIcc t (t + h)) :
        HasDerivAt g (du r x - du t x) r := by
      simpa [g, Pi.sub_def] using
        ((hpoint r (hr r hr') x).sub_const (u t x)).sub
          (((hasDerivAt_id r).sub_const t).mul_const (du t x))
    have hb (r : ℝ) (hr' : r ∈ uIcc t (t + h)) :
        ‖du r x - du t x‖ ≤ C * ‖h‖ :=
      (hmodulus r (hr r hr') x).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hr') hC)
    have hm := (convex_uIcc t (t + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun r hr' => (hd r hr').hasFDerivAt.hasFDerivWithinAt)
      (fun r hr' => by simpa only [ContinuousLinearMap.norm_toSpanSingleton] using hb r hr')
      left_mem_uIcc right_mem_uIcc
    simpa only [g, sub_self, zero_mul, sub_zero, add_sub_cancel_left,
      BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul, pow_two, mul_assoc] using hm
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have hrad : 0 < min δ (c / (C + 1)) := lt_min hδ (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad] with h hh
  have hh' : ‖h‖ < min δ (c / (C + 1)) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hsmall : C * ‖h‖ ≤ c := by
    have hmul := (lt_div_iff₀ (by linarith : 0 < C + 1)).mp (hh'.trans_le (min_le_right _ _))
    nlinarith [norm_nonneg h]
  calc
    _ ≤ C * ‖h‖ ^ 2 := hrem h (hh'.trans_le (min_le_left _ _))
    _ = (C * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg h)

end RicciFlow.VolumeDichotomy.Closing
