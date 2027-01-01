/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Reference
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Exponential

/-! # Separation of translated Bryant scalar profiles

The scalar curvature decays as an inverse power of the potential. Distinct constant
translations can therefore be distinguished at order `s⁻²`.
-/

noncomputable section
open Set Filter Topology
namespace BryantBlueprint.ReferenceScalar

variable {B : ℝ → ℝ} (h : ReferenceScalar B)

include h

/-- The weighted model slope can be evaluated on any asymptotically identical potential. -/
theorem weighted_slope_along {z : ℝ → ℝ} (hz : Tendsto z atTop atTop)
    (hr : Tendsto (fun s => s / z s) atTop (𝓝 1)) :
    Tendsto (fun s => s ^ 2 * deriv B (z s)) atTop (𝓝 (-(3 / 2 : ℝ))) := by
  have hh := (hr.pow 2).mul (h.weighted_derivative_limits.1.comp hz)
  rw [one_pow, one_mul] at hh
  apply hh.congr'
  filter_upwards [hz.eventually_gt_atTop 0] with s hs
  change (s / z s) ^ 2 * (z s ^ 2 * deriv B (z s)) = _
  field_simp

omit h in
private theorem shift_div_argument (c : ℝ) :
    Tendsto (fun s : ℝ => (s + c) / s) atTop (𝓝 1) := by
  have ht := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c).const_add 1
  rw [mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  change 1 + c * s⁻¹ = _
  field_simp

private theorem shift_difference_of_lt {c d : ℝ} (hcd : c < d) :
    Tendsto (fun s => s ^ 2 * (B (s + c) - B (s + d))) atTop
      (𝓝 ((d - c) * (3 / 2))) := by
  have hw (s : ℝ) : ∃ t : ℝ, 0 < s + c → t ∈ Ioo (s + c) (s + d) ∧
      B (s + d) - B (s + c) = (d - c) * deriv B t := by
    by_cases hs : 0 < s + c
    · have hm := exists_hasDerivAt_eq_slope B (deriv B) (add_lt_add_right hcd s)
          (h.smooth.continuousOn.mono (fun x hx => hs.trans_le hx.1))
          (fun x hx => h.hasDeriv (hs.trans hx.1))
      obtain ⟨t, ht, hp⟩ := hm
      refine ⟨t, fun _ => ⟨ht, ?_⟩⟩
      rw [eq_div_iff (sub_ne_zero.mpr (add_lt_add_right hcd s).ne')] at hp
      linarith
    · exact ⟨s, fun hs' => (hs hs').elim⟩
  choose m hm using hw
  have hs : ∀ᶠ s : ℝ in atTop, 0 < s + c := by
    filter_upwards [eventually_gt_atTop (-c)] with s hs using by linarith
  have hmTop : Tendsto m atTop atTop := tendsto_atTop_mono'
    (f₁ := fun s : ℝ => s + c) atTop
    (hs.mono fun s hs => (hm s hs).1.1.le) (tendsto_atTop_add_const_right _ c tendsto_id)
  have hmdiv : Tendsto (fun s => m s / s) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift_div_argument c) (shift_div_argument d)
    · filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with s hs hp
      exact div_le_div_of_nonneg_right (hm s hs).1.1.le hp.le
    · filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with s hs hp
      exact div_le_div_of_nonneg_right (hm s hs).1.2.le hp.le
  have hratio : Tendsto (fun s => s / m s) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one, Pi.inv_apply] using hmdiv.inv₀ one_ne_zero
  have hlim := (h.weighted_slope_along hmTop hratio).const_mul (c - d)
  have hh : (c - d) * (-(3 / 2 : ℝ)) = (d - c) * (3 / 2) := by ring
  rw [hh] at hlim
  apply hlim.congr'
  filter_upwards [hs] with s hs
  linear_combination s ^ 2 * (hm s hs).2

/-- For two fixed phase translations the leading scalar difference detects their displacement. -/
theorem shift_difference (c d : ℝ) :
    Tendsto (fun s => s ^ 2 * (B (s + c) - B (s + d))) atTop
      (𝓝 ((d - c) * (3 / 2))) := by
  rcases lt_trichotomy c d with hcd | rfl | hdc
  · exact h.shift_difference_of_lt hcd
  · simp
  · have hh := (h.shift_difference_of_lt hdc).neg
    convert hh using 1
    · ext s
      ring
    · congr 1
      ring

/-- Two exponential scalar matches necessarily give the same translation. -/
theorem unique_matching {F : ℝ → ℝ} {c d : ℝ}
    (hc : ExpSmall (fun s => F s - B (s + c)))
    (hd : ExpSmall (fun s => F s - B (s + d))) : d = c := by
  have hh := (hd.pow_mul 2).tendsto_zero.sub (hc.pow_mul 2).tendsto_zero
  have hh' : Tendsto (fun s => s ^ 2 * (B (s + c) - B (s + d))) atTop (𝓝 0) := by
    convert hh using 1
    · ext s
      ring
    · simp
  have he := tendsto_nhds_unique (h.shift_difference c d) hh'
  linarith

end BryantBlueprint.ReferenceScalar
