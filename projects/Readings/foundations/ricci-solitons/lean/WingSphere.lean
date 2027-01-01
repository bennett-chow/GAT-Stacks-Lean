/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Spherical orbits in Lai's construction

We check the real-variable estimates used after deriving the vertical
curvature formula and the concavity bound in the orbit space. The last
two steps compare the squared orbit radius with a logarithmic barrier.
The warped product identities, volume estimates and Ricci flow inputs
are separate geometric arguments.
-/

open Set Real Filter
open scoped Topology

namespace RicciFlow.Geometry.WingSphere

-- BEGIN READER vertical
theorem vertical {u H v K : ℝ} (hu : 0 < u) (hH : 0 < H)
    (hv : 0 ≤ v) (hg : v * H ≤ u) (hk : K * u ^ 2 + v ^ 2 = 1) :
    1 / u ^ 2 ≤ K + 1 / H ^ 2 := by
  have hsq := pow_le_pow_left₀ hv ((le_div_iff₀ hH).mpr hg) 2
  rw [div_pow] at hsq
  have h : 1 ≤ (K + 1 / H ^ 2) * u ^ 2 := by
    rw [add_mul, div_mul_eq_mul_div, one_mul]
    linarith
  exact (div_le_iff₀ (by positivity : 0 < u ^ 2)).mpr h
-- END READER vertical

-- BEGIN READER cap
theorem cap {r H u K : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hH : 3 * r / 32 ≤ H) (hk : K ≤ 1 / r ^ 2)
    (hi : 1 / u ^ 2 ≤ K + 1 / H ^ 2) :
    r / 11 ≤ min (r / 8) u := by
  have hh : 0 < H := by linarith
  have he : 1 / H ^ 2 ≤ (32 / 3) ^ 2 / r ^ 2 := by
    field_simp
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 3 * r / 32) hH 2]
  have ha : 1 / u ^ 2 ≤ 121 / r ^ 2 := by
    calc
      _ ≤ 1 / r ^ 2 + (32 / 3) ^ 2 / r ^ 2 := hi.trans (add_le_add hk he)
      _ ≤ _ := by rw [← add_div]; gcongr; norm_num
  field_simp at ha
  exact le_min (by linarith) (by nlinarith [sq_nonneg (r - 11 * u)])
-- END READER cap

-- BEGIN READER room
theorem room {r u w d : ℝ} (hr : 0 < r) (hu : r ≤ u)
    (hd : d ≤ r / 32) (hl : u - w ≤ d) :
    r / 8 ≤ min (r / 8) w := by
  exact le_min le_rfl (by linarith)
-- END READER room

-- BEGIN READER growth
theorem growth {H u v a b : ℝ} (hH : 0 < H) (hu : 0 < u)
    (hb : 0 < b) (hv : 0 ≤ v) (hg : v ≤ u / H) (ha : a ≤ v)
    (hx : b * (1 - v ^ 2) ≤ u * a) :
    b * H ^ 2 / (b + H) ≤ u ^ 2 := by
  have hsq := pow_le_pow_left₀ hv hg 2
  have hz : b * (1 - (u / H) ^ 2) ≤ u * (u / H) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hsq 1) hb.le).trans
      (hx.trans (mul_le_mul_of_nonneg_left (ha.trans hg) hu.le))
  field_simp at hz ⊢
  linarith
-- END READER growth

-- BEGIN READER decay
theorem decay {H U R b C : ℝ} (hH : 0 < H) (hb : 0 < b) (hR : 0 ≤ R)
    (hg : b * H ^ 2 / (b + H) ≤ U) (hp : R * U ≤ C) :
    R ≤ C * (1 / H ^ 2 + 1 / (b * H)) := by
  have h := (mul_le_mul_of_nonneg_left hg hR).trans hp
  field_simp at h ⊢
  linarith
-- END READER decay

-- BEGIN READER barrier
theorem barrier {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t : ℝ => t - log (1 + t)) (1 - 1 / (1 + s)) s ∧
      1 - 1 / (1 + s) + (s - log (1 + s)) / s ^ 2 ≤ 1 := by
  have hp : 0 < 1 + s := by linarith
  constructor
  · exact (hasDerivAt_id' s).sub (((hasDerivAt_id' s).const_add 1).log hp.ne')
  · have h := Real.one_sub_inv_le_log_of_pos hp
    rw [← one_div] at h
    have hm : (s - log (1 + s)) / s ^ 2 ≤ 1 / (1 + s) := by
      field_simp at h ⊢
      linarith
    linarith
-- END READER barrier

-- BEGIN READER compare
theorem compare {z v : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T)
    (hc : ContinuousOn z (Icc 0 T)) (hz : 0 ≤ z 0)
    (hd : ∀ t ∈ Ioc 0 T, HasDerivAt z (v t) t)
    (he : ∀ t ∈ Ioc 0 T, 1 ≤ v t + z t / t ^ 2) :
    T - log (1 + T) ≤ z T := by
  let f : ℝ → ℝ := fun t => z t - (t - log (1 + t))
  have hf : ContinuousOn f (Icc 0 T) := hc.sub (continuousOn_id.sub
    ((continuousOn_const.add continuousOn_id).log
      (fun t ht => ne_of_gt (by change 0 < 1 + t; linarith [ht.1]))))
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht) hf
  suffices 0 ≤ f s from sub_nonneg.mp (this.trans (hm (right_mem_Icc.mpr ht)))
  by_contra! hneg
  have hpos : 0 < s := hs.1.lt_of_ne (by
    intro h
    subst s
    simp [f, not_lt.mpr hz] at hneg)
  have hi : s ∈ Ioc 0 T := ⟨hpos, hs.2⟩
  have df : HasDerivAt f (v s - (1 - 1 / (1 + s))) s :=
    (hd s hi).sub (barrier hpos).1
  have hleft : v s - (1 - 1 / (1 + s)) ≤ 0 := by
    apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp df).1
    filter_upwards [Ioo_mem_nhdsLT hpos] with t h
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hm (show t ∈ Icc 0 T from ⟨h.1.le, h.2.le.trans hs.2⟩)))
      (sub_nonpos.mpr h.2.le)
  have hlt : z s < s - log (1 + s) := sub_neg.mp hneg
  linarith [(barrier hpos).2, he s hi, div_lt_div_of_pos_right hlt (by positivity : 0 < s ^ 2)]
-- END READER compare

end RicciFlow.Geometry.WingSphere
