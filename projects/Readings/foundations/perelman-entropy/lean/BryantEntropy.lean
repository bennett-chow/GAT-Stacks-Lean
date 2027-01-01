/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial identities and the first correction to a limiting entropy

The analytic statements apply to an antiderivative and its derivative on a half-line.
The application to the Bryant flow requires geometric estimates proved in the text.
-/

namespace RicciFlow.Analysis.Entropy

open Filter Set
open scoped Topology

/-- A sublinear distance scale collapses the spheres. A linear one preserves their radius. -/
-- BEGIN READER scaled_sphere_radius
theorem scaled_sphere_radius {a r : ℝ → ℝ} {k s : ℝ}
    (ha : ∀ᶠ x in atTop, 0 ≤ a x)
    (hk : Tendsto (fun x => a x ^ 2 / x) atTop (𝓝 k))
    (hr : Tendsto r atTop atTop)
    (hs : Tendsto (fun t => r t / t) atTop (𝓝 s)) :
    Tendsto (fun t => a (r t) / Real.sqrt t) atTop (𝓝 (Real.sqrt (k * s))) := by
  apply ((hk.comp hr).mul hs).sqrt.congr'
  filter_upwards [hr.eventually ha, hr.eventually (eventually_gt_atTop 0)] with t ht hp
  simp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ hp.ne', Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ht]
-- END READER scaled_sphere_radius

/-- The radial soliton equation cancels the second derivative of the warping function. -/
-- BEGIN READER radial_drift_derivative
theorem radial_drift_derivative {a v f : ℝ → ℝ} {r m w : ℝ}
    (ha : 0 < a r) (hv : HasDerivAt a (v r) r) (hw : HasDerivAt v w r)
    (hf : HasDerivAt f (-(m * w) / a r) r) :
    HasDerivAt (fun s => f s + m * (v s / a s)) (-m * (v r / a r) ^ 2) r := by
  convert hf.add ((hw.div hv ha.ne').const_mul m) using 1
  field_simp
  ring
-- END READER radial_drift_derivative

/-- Combine the divergence terms in the score with the warped-product scalar curvature. -/
-- BEGIN READER radial_fisher_cancellation
theorem radial_fisher_cancellation {a m v w : ℝ} (ha : 0 < a) :
    2 * (m * ((w * a - v * v) / a ^ 2)) + (m * (v / a)) ^ 2 +
      (-2 * m * w / a + m * (m - 1) * (1 - v ^ 2) / a ^ 2) =
    m * (m - 1 - v ^ 2) / a ^ 2 := by
  field_simp
  ring
-- END READER radial_fisher_cancellation

/-- A bounded upper remainder has a limit if a vanishing correction makes it increasing. -/
-- BEGIN READER log_remainder_limit
theorem log_remainder_limit {F W E e : ℝ → ℝ} {r c M : ℝ} (hr : 0 < r)
    (hF : ∀ t ≥ r, HasDerivAt F (W t) t)
    (hE : ∀ t ≥ r, HasDerivAt E (e t) t)
    (hz : Tendsto E atTop (𝓝 0))
    (hu : ∀ t ≥ r, F t - c * Real.log t ≤ M)
    (hl : ∀ t ≥ r, c / t ≤ W t + e t) :
    ∃ L : ℝ, Tendsto (fun t => F t - c * Real.log t) atTop (𝓝 L) := by
  let G := fun t => F t - c * Real.log t + E t
  have hd (t : ℝ) (ht : r ≤ t) :
      HasDerivAt G (W t - c * t⁻¹ + e t) t :=
    ((hF t ht).sub ((Real.hasDerivAt_log (hr.trans_le ht).ne').const_mul c)).add (hE t ht)
  have hmono : MonotoneOn G (Ici r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici r)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hrt : r ≤ t := interior_subset ht
      rw [(hd t hrt).deriv, ← div_eq_mul_inv]
      linarith [hl t hrt]
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds zero_lt_one))
  let b := max r s
  have hb : r ≤ b := le_max_left _ _
  let g := fun t => G (max b t)
  have hg : Monotone g := fun _ _ h =>
    hmono (hb.trans (le_max_left _ _)) (hb.trans (le_max_left _ _)) (max_le_max_left _ h)
  have hbd : BddAbove (range g) := by
    refine ⟨M + 1, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact add_le_add (hu _ (hb.trans (le_max_left b t)))
      (hs _ ((le_max_right r s).trans (le_max_left b t))).le
  refine ⟨⨆ t, g t, ?_⟩
  have h := (tendsto_atTop_ciSup hg hbd).sub hz
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop b] with t ht
  simp [g, max_eq_right ht, G]
-- END READER log_remainder_limit

/-- With a converging logarithmic remainder, decreasing slopes determine the first correction. -/
-- BEGIN READER scaled_derivative_limit
theorem scaled_derivative_limit {F W : ℝ → ℝ} {r c L : ℝ}
    (hF : ∀ t ≥ r, HasDerivAt F (W t) t)
    (hm : AntitoneOn W (Ici r))
    (hl : Tendsto (fun t => F t - c * Real.log t) atTop (𝓝 L)) :
    Tendsto (fun t => t * W t) atTop (𝓝 c) := by
  have hlog : HasDerivAt (fun k => c * Real.log k) c 1 := by
    simpa using (Real.hasDerivAt_log one_ne_zero).const_mul c
  obtain ⟨hleft, hright⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hlog
  have hsec (k : ℝ) (hk : 0 < k) :
      Tendsto (fun t => (F (t * k) - F t) / (k - 1)) atTop
        (𝓝 (slope (fun x => c * Real.log x) 1 k)) := by
    have ht : Tendsto (fun t : ℝ => t * k) atTop atTop := tendsto_id.atTop_mul_const hk
    have h := (((hl.comp ht).sub hl).add_const (c * Real.log k)).div_const (k - 1)
    rw [slope_def_field, Real.log_one, mul_zero, sub_zero]
    rw [sub_self, zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t hpos
    simp only [Function.comp_apply, Real.log_mul hpos.ne' hk.ne']
    ring
  have hd (t x : ℝ) (hx : r ≤ t * x) :
      HasDerivAt (fun y => F (t * y)) (t * W (t * x)) x := by
    simpa [Function.comp_def, mul_comm] using
      (hF (t * x) hx).comp x ((hasDerivAt_id' x).const_mul t)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨k, hak, hk⟩ := ((hright.eventually (lt_mem_nhds ha)).and
      (show ∀ᶠ k : ℝ in 𝓝[>] 1, 1 < k from self_mem_nhdsWithin)).exists
    filter_upwards [(hsec k (zero_lt_one.trans hk)).eventually (lt_mem_nhds hak),
      eventually_gt_atTop (0 : ℝ), eventually_ge_atTop r] with t ht hp hr
    have htx {x : ℝ} (hx : 1 ≤ x) : t ≤ t * x := le_mul_of_one_le_right hp.le hx
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun y => F (t * y))
      (fun y => t * W (t * y)) hk
      (fun y hy => (hd t y (hr.trans (htx hy.1))).continuousAt.continuousWithinAt)
      (fun y hy => hd t y (hr.trans (htx hy.1.le)))
    rw [mul_one] at he
    exact ht.trans_le (he ▸ mul_le_mul_of_nonneg_left
      (hm hr (hr.trans (htx hx.1.le)) (htx hx.1.le)) hp.le)
  · intro a ha
    obtain ⟨k, hka, hk, hk0⟩ := ((hleft.eventually (gt_mem_nhds ha)).and
      ((show ∀ᶠ k : ℝ in 𝓝[<] 1, k < 1 from self_mem_nhdsWithin).and
        (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)))).exists
    have htend : Tendsto (fun t : ℝ => t * k) atTop atTop := tendsto_id.atTop_mul_const hk0
    filter_upwards [(hsec k hk0).eventually (gt_mem_nhds hka),
      eventually_gt_atTop (0 : ℝ), htend.eventually (eventually_ge_atTop r)] with t ht hp hr
    have htx {x : ℝ} (hx : k ≤ x) : r ≤ t * x := hr.trans (mul_le_mul_of_nonneg_left hx hp.le)
    obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun y => F (t * y))
      (fun y => t * W (t * y)) hk
      (fun y hy => (hd t y (htx hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hd t y (htx hy.1.le))
    have hxt := mul_le_of_le_one_right hp.le hx.2.le
    have hxr := htx hx.1.le
    rw [mul_one, ← neg_div_neg_eq, neg_sub, neg_sub] at he
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (hm hxr (hxr.trans hxt) hxt) hp.le).trans
      he.le) ht
-- END READER scaled_derivative_limit

end RicciFlow.Analysis.Entropy
