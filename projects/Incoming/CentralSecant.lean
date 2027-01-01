/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the scalar trace and central comparison.
-/
import ScalarMonotone
import Mathlib.Analysis.Convex.Deriv

/-! # Chords, tangent lines and the error at a central node

Only the uncorrected trace is prescribed at zero. The derivative is
evaluated at a positive time. In geometric applications d is twice the
complex dimension.
-/

open Set Filter
open scoped Topology

namespace MMPCheck

/-- A sequence giving the almost everywhere trace suffices for the lower
bound. The displayed version has been multiplied by b. -/
theorem central_chord {T b t d u : ℝ} {F : ℝ → ℝ} {a : ℕ → ℝ}
    (ht : 0 < t) (htb : t < b) (hbT : b < T)
    (hc : ConcaveOn ℝ (Ioo 0 T) (fun s => F s - d * s * Real.log s))
    (ha : Tendsto a atTop (𝓝[>] 0)) (hu : Tendsto (fun i => F (a i)) atTop (𝓝 u)) :
    (b - t) * u + t * F b + d * b * t * Real.log (t / b) ≤ b * F t := by
  have hb := ht.trans htb
  let k := ((F b - d * b * Real.log b) - (F t - d * t * Real.log t)) / (b - t)
  have hr : u ≤ F t - d * t * Real.log t - k * t := by
    have hl := hu.sub ((scalarShift_tendsto d k).comp ha)
    rw [sub_zero] at hl
    refine le_of_tendsto hl ?_
    filter_upwards [ha.eventually (Ioo_mem_nhdsGT ht)] with i hi
    have hs : k ≤ ((F t - d * t * Real.log t) -
        (F (a i) - d * a i * Real.log (a i))) / (t - a i) :=
      hc.slope_anti_adjacent ⟨hi.1, hi.2.trans (htb.trans hbT)⟩ ⟨hb, hbT⟩ hi.2 htb
    have he := (le_div_iff₀ (sub_pos.mpr hi.2)).mp hs
    change F (a i) - scalarShift d k (a i) ≤ _
    unfold scalarShift
    linarith only [he]
  have hk : k * (b - t) = (F b - d * b * Real.log b) - (F t - d * t * Real.log t) :=
    div_mul_cancel₀ _ (sub_pos.mpr htb).ne'
  rw [Real.log_div ht.ne' hb.ne']
  linarith only [mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr htb.le), congrArg (t * ·) hk]

/-- Backward support inequality, including the first step from the initial trace. -/
theorem central_support {F : ℝ → ℝ} {a t v d T : ℝ}
    (ha : 0 ≤ a) (hat : a < t) (ht : t < T)
    (hc : ConcaveOn ℝ (Ioo 0 T) (fun s => F s - d * s * Real.log s))
    (hF : Tendsto F (𝓝[>] 0) (𝓝 (F 0))) (hv : HasDerivAt F v t) :
    F a - d * a * Real.log a + (v - d * (Real.log t + 1)) * (t - a) ≤
      F t - d * t * Real.log t := by
  have ht₀ := ha.trans_lt hat
  let k := v - d * (Real.log t + 1)
  have hd : HasDerivAt (fun s => F s - d * s * Real.log s) k t := by
    simp only [k, mul_assoc]
    exact hv.sub ((Real.hasDerivAt_mul_log ht₀.ne').const_mul d)
  have h (r : ℝ) (hr : r ∈ Ioo 0 t) :
      F r - scalarShift d k r ≤ F t - d * t * Real.log t - k * t := by
    have hl := hc.le_slope_of_hasDerivAt ⟨hr.1, hr.2.trans ht⟩ ⟨ht₀, ht⟩ hr.2 hd
    rw [slope_def_field] at hl
    have hs := (le_div_iff₀ (sub_pos.mpr hr.2)).mp hl
    unfold scalarShift
    linarith only [hs]
  have hl : F a - scalarShift d k a ≤ F t - d * t * Real.log t - k * t := by
    rcases ha.eq_or_lt with rfl | hpos
    · have hlim := hF.sub (scalarShift_tendsto d k)
      rw [sub_zero] at hlim
      rw [show scalarShift d k 0 = 0 by simp [scalarShift], sub_zero]
      exact le_of_tendsto hlim (Eventually.mono (Ioo_mem_nhdsGT ht₀) h)
    exact h a ⟨hpos, hat⟩
  unfold scalarShift k at hl
  linarith only [hl]

/-- The pointwise upper estimate for the scalar speed used for the volume bound. -/
theorem central_speed_bound {F : ℝ → ℝ} {t v d T : ℝ} (ht : t ∈ Ioo 0 T)
    (hc : ConcaveOn ℝ (Ioo 0 T) (fun s => F s - d * s * Real.log s))
    (hF : Tendsto F (𝓝[>] 0) (𝓝 (F 0))) (hv : HasDerivAt F v t) :
    v ≤ (F t - F 0) / t + d := by
  rw [← sub_le_iff_le_add, le_div_iff₀ ht.1]
  linarith only [central_support le_rfl ht.1 ht.2 hc hF hv]

/-- An upper bound for the accumulated error, zero at the initial face. -/
noncomputable def centralCost (d h t : ℝ) : ℝ :=
  if t = 0 then 0 else d * h * (1 + Real.log t - Real.log h)

/-- The shifted old value is below the input that produces the shifted
new value in one exponential step. -/
theorem central_shifted_input {F : ℝ → ℝ} {a h t v d T : ℝ}
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hh : 0 < h) (he : a + h = t) (ht : t < T)
    (hc : ConcaveOn ℝ (Ioo 0 T) (fun s => F s - d * s * Real.log s))
    (hF : Tendsto F (𝓝[>] 0) (𝓝 (F 0))) (hv : HasDerivAt F v t) :
    F a + centralCost d h a ≤ F t - h * v + centralCost d h t := by
  have hat : a < t := he ▸ lt_add_of_pos_right a hh
  have ht₀ := ha.trans_lt hat
  have hs := central_support ha hat ht hc hF hv
  rw [centralCost, centralCost, ite_eq_right ht₀.ne']
  rcases ha.eq_or_lt with rfl | hpos
  · rw [ite_eq_left rfl]
    rw [zero_add] at he
    subst t
    linarith only [hs]
  rw [ite_eq_right hpos.ne']
  have hl := Real.log_le_sub_one_of_pos (div_pos hpos ht₀)
  rw [Real.log_div hpos.ne' ht₀.ne'] at hl
  have hk := mul_le_mul_of_nonneg_right hl ht₀.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ ht₀.ne'] at hk
  have hlog := mul_le_mul_of_nonneg_left hk hd
  rw [← he] at hs hlog ⊢
  linarith only [hs, hlog]

end MMPCheck
