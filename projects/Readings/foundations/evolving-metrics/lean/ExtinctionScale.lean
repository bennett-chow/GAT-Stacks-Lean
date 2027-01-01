/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Measuring the remaining life of a shrinking three-dimensional flow

The Ricci-flow calculation gives the derivative of the inverse volume scale.
These one-variable limits convert the smooth normalized limit back to original time.
-/

open Filter Set
open scoped Topology

namespace RicciFlow.ExtinctionScale

/-- In original time the derivative of the inverse scale is minus two thirds of the
normalized mean scalar curvature. -/
theorem inverse_scale_derivative {a : ℝ → ℝ} {t r : ℝ} (ha : a t ≠ 0)
    (hd : HasDerivAt a ((2 / 3) * r * (a t) ^ 2) t) :
    HasDerivAt (fun u => (a u)⁻¹) (-(2 / 3) * r) t := by
  convert hd.inv ha using 1
  field_simp

/-- At a finite extinction time, the inverse scale divided by the remaining time has a
limit determined by the normalized mean scalar curvature. -/
theorem inverse_scale_div_remaining {a₀ T rLimit : ℝ} (hT : a₀ < T) {b r : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo a₀ T, HasDerivAt b (-(2 / 3) * r t) t)
    (hb : Tendsto b (𝓝[<] T) (𝓝 0)) (hr : Tendsto r (𝓝[<] T) (𝓝 rLimit)) :
    Tendsto (fun t => b t / (T - t)) (𝓝[<] T) (𝓝 ((2 / 3) * rLimit)) := by
  apply HasDerivAt.lhopital_zero_left_on_Ioo hT hd
      (g' := fun _ => -1) (fun t _ => ?_) (fun _ _ => by norm_num) hb
  · have hi : Tendsto (fun x : ℝ => x) (𝓝[<] T) (𝓝 T) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := T)).sub hi
  · simpa using hr.const_mul (2 / 3)
  · simpa using (hasDerivAt_id t).const_sub T

/-- If both normalized scalar extrema converge to the same positive rLimit, use this theorem
with either extremum for Q. The factors of rLimit cancel. -/
theorem scalar_times_remaining {T rLimit : ℝ} {b Q : ℝ → ℝ} (hr : 0 < rLimit)
    (hb : ∀ᶠ t in 𝓝[<] T, b t ≠ 0)
    (hbT : Tendsto (fun t => b t / (T - t)) (𝓝[<] T) (𝓝 ((2 / 3) * rLimit)))
    (hQ : Tendsto (fun t => b t * Q t) (𝓝[<] T) (𝓝 rLimit)) :
    Tendsto (fun t => Q t * (T - t)) (𝓝[<] T) (𝓝 (3 / 2)) := by
  have hc : (2 / 3 : ℝ) * rLimit ≠ 0 := by positivity
  have h := hQ.div hbT hc
  have hvalue : rLimit / ((2 / 3) * rLimit) = 3 / 2 := by field_simp
  rw [hvalue] at h
  apply h.congr'
  filter_upwards [hb, self_mem_nhdsWithin] with t ht htT
  have htime : T - t ≠ 0 := (sub_pos.mpr (show t < T from htT)).ne'
  change (b t * Q t) / (b t / (T - t)) = Q t * (T - t)
  field_simp

/-- A whole fixed compact interval of rescaled times lies in the original time domain
eventually whenever its right endpoint precedes the limiting rescaled extinction time. -/
theorem eventually_rescaled_time_window {t Q : ℕ → ℝ} {T L A B : ℝ} (hT : 0 < T)
    (ht : Tendsto t atTop (𝓝 T)) (hQ : Tendsto Q atTop atTop)
    (hL : Tendsto (fun i => Q i * (T - t i)) atTop (𝓝 L)) (hB : B < L) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc A B, t i + s / Q i ∈ Ioo 0 T := by
  have hleft : Tendsto (fun i => t i + A / Q i) atTop (𝓝 T) := by
    simpa using ht.add ((tendsto_const_nhds (x := A)).div_atTop hQ)
  filter_upwards [hleft.eventually_const_lt hT, hL.eventually_const_lt hB,
    hQ.eventually (eventually_gt_atTop 0)] with i hi hl hpos
  intro s hs
  constructor
  · exact hi.trans_le (add_le_add le_rfl (div_le_div_of_nonneg_right hs.1 hpos.le))
  · have hlt : s / Q i < T - t i := (div_lt_iff₀ hpos).mpr (by
      rw [mul_comm]
      exact hs.2.trans_lt hl)
    linarith

end RicciFlow.ExtinctionScale
