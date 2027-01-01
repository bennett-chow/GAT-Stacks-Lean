import TwoRadius.Comparison

open Set Filter Topology

namespace TwoRadius

/-- A strictly decreasing flux with terminal value zero is positive. -/
theorem positive_of_decreasing_to_zero {F : ℝ → ℝ}
    (hd : ∀ s, 0 < s → deriv F s < 0) (hlim : Tendsto F atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) : 0 < F s := by
  have ha : StrictAntiOn F (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · intro x hx
      exact (differentiableAt_of_deriv_ne_zero (hd x hx).ne).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun t ht => hd t ht
  have hlt : s < s+1 := by linarith
  have hh := ha hs (hs.trans hlt) hlt
  have hle : 0 ≤ F (s+1) := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (s+1)] with t ht
    exact ha.antitoneOn (hs.trans hlt) ((hs.trans hlt).trans_le ht) ht
  linarith

/-- A nonincreasing flux with zero bolt and end values vanishes everywhere. -/
theorem zero_of_flux {F : ℝ → ℝ} (hc : ContinuousOn F (Ici 0)) (h0 : F 0 = 0)
    (hlim : Tendsto F atTop (𝓝 0)) (hd : ∀ s, 0 < s → DifferentiableAt ℝ F s)
    (hsign : ∀ s, 0 < s → deriv F s ≤ 0) {s : ℝ} (hs : 0 ≤ s) : F s = 0 := by
  have ha : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hc
    · rw [interior_Ici]
      exact fun t ht => (hd t ht).differentiableWithinAt
    · rw [interior_Ici]; exact fun t ht => hsign t ht
  apply le_antisymm
  · simpa only [h0] using ha (show 0 ∈ Ici (0:ℝ) by simp) hs hs
  · apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop s] with t ht
    exact ha hs (hs.trans ht) ht

/-- First down-crossing, allowing a tangential zero. -/
theorem firstDownZero {z : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : Continuous z) (h0 : 0 < z 0) (hn : z t < 0)
    (hd : ∀ s, 0 < s → DifferentiableAt ℝ z s) :
    ∃ k, 0 < k ∧ k < t ∧ z k = 0 ∧ deriv z k ≤ 0 := by
  let Z := {s : ℝ | z s = 0}
  have hz : (Icc 0 t ∩ Z).Nonempty := by
    obtain ⟨s,hm,he⟩ := intermediate_value_Icc' ht.le hc.continuousOn
      (show 0 ∈ Icc (z t) (z 0) from ⟨hn.le,h0.le⟩)
    exact ⟨s, hm, he⟩
  obtain ⟨k,hk,hmin⟩ := (isCompact_Icc.inter_right (isClosed_eq hc continuous_const)).exists_isLeast hz
  have hk₀ := lt_of_le_of_ne hk.1.1 (by rintro rfl; exact h0.ne' hk.2)
  have hkt := lt_of_le_of_ne hk.1.2 (by rintro rfl; exact hn.ne hk.2)
  refine ⟨k,hk₀,hkt,hk.2,?_⟩
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hd k hk₀).hasDerivAt).1
  filter_upwards [Ioo_mem_nhdsLT hk₀] with s hs
  have hspos : 0 < z s := by
    by_contra! h
    obtain ⟨j,hj,he⟩ := intermediate_value_Icc' hs.1.le hc.continuousOn
      (show 0 ∈ Icc (z s) (z 0) from ⟨h,h0.le⟩)
    exact (hj.2.trans_lt hs.2).not_ge
      (hmin (show j ∈ Icc 0 t ∩ Z from ⟨⟨hj.1,hj.2.trans (hs.2.le.trans hkt.le)⟩,he⟩))
  rw [slope_def_field, show z k = 0 from hk.2, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos hspos.le (sub_nonpos.mpr hs.2.le)

end TwoRadius
