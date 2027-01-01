import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! Weighted Sturm comparison on a half-line. The comparison solution may vanish at
an endpoint. Using the Wronskian avoids a quotient by that solution. -/

open Set Filter Topology

namespace TwoRadius

/-- The weighted Sturm equation in divergence form on the principal interval. -/
structure Solves (w V y : ℝ → ℝ) : Prop where
  diff : ∀ s, 0 < s → DifferentiableAt ℝ y s
  flux : ∀ s, 0 < s → HasDerivAt (fun t => w t * deriv y t) (-(w s * V s * y s)) s

/-- The order of the arguments fixes the sign of the potential difference. -/
noncomputable def wronskian (w p y : ℝ → ℝ) (s : ℝ) : ℝ :=
  p s * (w s * deriv y s) - y s * (w s * deriv p s)

theorem wronskian_derivative {w V U p y : ℝ → ℝ} (hp : Solves w U p)
    (hy : Solves w V y) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (wronskian w p y) (w s * (U s - V s) * p s * y s) s := by
  convert (((hp.diff s hs).hasDerivAt.mul (hy.flux s hs)).sub
    ((hy.diff s hs).hasDerivAt.mul (hp.flux s hs))) using 1 <;> first | rfl | ring

theorem increasingOnSegment {g : ℝ → ℝ} {l r : ℝ}
    (hc : ContinuousOn g (Icc l r)) (hd : ∀ s ∈ Ioo l r, 0 < deriv g s) :
    StrictMonoOn g (Icc l r) :=
  strictMonoOn_of_deriv_pos (convex_Icc ..) hc (by simpa only [interior_Icc] using hd)

/-- A zero with negative values immediately to its right has nonpositive derivative. -/
theorem deriv_nonpos_right {q : ℝ → ℝ} {l r : ℝ} (h : l < r)
    (hd : DifferentiableAt ℝ q l) (hz : q l = 0) (hn : ∀ s ∈ Ioo l r, q s < 0) :
    deriv q l ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
  filter_upwards [Ioo_mem_nhdsGT h] with s hs
  rw [slope_def_field, hz, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (hn s hs).le (sub_nonneg.mpr hs.1.le)

/-- A zero approached through negative values from the left has nonnegative derivative. -/
theorem deriv_nonneg_left {q : ℝ → ℝ} {l r : ℝ} (h : l < r)
    (hd : DifferentiableAt ℝ q r) (hz : q r = 0) (hn : ∀ s ∈ Ioo l r, q s < 0) :
    0 ≤ deriv q r := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).1
  filter_upwards [Ioo_mem_nhdsLT h] with s hs
  rw [slope_def_field, hz, sub_zero]
  rw [div_eq_mul_inv]
  exact mul_nonneg_of_nonpos_of_nonpos (hn s hs).le (inv_nonpos.mpr (sub_nonpos.mpr hs.2.le))

/-- A positive tail starting at a zero has nonnegative outgoing derivative. -/
theorem deriv_nonneg_right {q : ℝ → ℝ} {l : ℝ} (hd : DifferentiableAt ℝ q l)
    (hz : q l = 0) (hp : ∀ s, l < s → 0 < q s) : 0 ≤ deriv q l := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
  filter_upwards [self_mem_nhdsWithin (a := l) (s := Ioi l)] with s hs
  rw [slope_def_field, hz, sub_zero]
  exact div_nonneg (hp s hs).le (sub_nonneg.mpr (le_of_lt hs))

/-- Select the nearest two zeros around a negative value and the last zero before
the positive tail. This requires continuity only, including when a zero is tangent. -/
theorem crossingIntervals {q : ℝ → ℝ} (hc : Continuous q) {s₀ t : ℝ} (hst : s₀ ≤ t)
    (hstart : 0 ≤ q s₀) (ht : q t < 0) (htail : ∀ᶠ s in atTop, 0 < q s) :
    ∃ l r R, s₀ ≤ l ∧ l < t ∧ t < r ∧ r ≤ R ∧
      q l = 0 ∧ q r = 0 ∧ q R = 0 ∧
      (∀ s ∈ Ioo l r, q s < 0) ∧ (∀ s, R < s → 0 < q s) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 htail
  let b := max T (t+1)
  have htb : t < b := lt_of_lt_of_le (by linarith : t < t+1) (le_max_right ..)
  have hb : 0 < q b := hT b (le_max_left ..)
  let Z := {s : ℝ | q s = 0}
  have hcZ : IsClosed Z := isClosed_eq hc continuous_const
  have hzL : (Icc s₀ t ∩ Z).Nonempty := by
    obtain ⟨s, hmem, he⟩ := intermediate_value_Icc' hst hc.continuousOn
      (show 0 ∈ Icc (q t) (q s₀) from ⟨ht.le, hstart⟩)
    exact ⟨s, hmem, he⟩
  have hzR : (Icc t b ∩ Z).Nonempty := by
    obtain ⟨s, hmem, he⟩ := intermediate_value_Icc htb.le hc.continuousOn
      (show 0 ∈ Icc (q t) (q b) from ⟨ht.le, hb.le⟩)
    exact ⟨s, hmem, he⟩
  obtain ⟨l, hl, hmax⟩ := (isCompact_Icc.inter_right hcZ).exists_isGreatest hzL
  obtain ⟨r, hr, hmin⟩ := (isCompact_Icc.inter_right hcZ).exists_isLeast hzR
  obtain ⟨R, hR, hlast⟩ := (isCompact_Icc.inter_right hcZ).exists_isGreatest hzR
  have hlt : l < t := lt_of_le_of_ne hl.1.2 (by rintro rfl; exact ht.ne hl.2)
  have htr : t < r := lt_of_le_of_ne hr.1.1 (by rintro rfl; exact ht.ne hr.2)
  refine ⟨l, r, R, hl.1.1, hlt, htr, hlast hr, hl.2, hr.2, hR.2, ?_, ?_⟩
  · intro s hs
    by_contra! h
    by_cases hst' : s ≤ t
    · obtain ⟨j, hj, he⟩ := intermediate_value_Icc' hst' hc.continuousOn
        (show 0 ∈ Icc (q t) (q s) from ⟨ht.le, h⟩)
      exact (hs.1.trans_le hj.1).not_ge
        (hmax (show j ∈ Icc s₀ t ∩ Z from ⟨⟨hl.1.1.trans (hs.1.le.trans hj.1), hj.2⟩, he⟩))
    · obtain ⟨j, hj, he⟩ := intermediate_value_Icc (le_of_not_ge hst') hc.continuousOn
        (show 0 ∈ Icc (q t) (q s) from ⟨ht.le, h⟩)
      exact (hj.2.trans_lt hs.2).not_ge
        (hmin (show j ∈ Icc t b ∩ Z from ⟨⟨hj.1, hj.2.trans (hs.2.le.trans hr.1.2)⟩, he⟩))
  · intro s hs
    by_cases hsb : b ≤ s
    · exact hT s ((le_max_left ..).trans hsb)
    by_contra! h
    obtain ⟨j, hj, he⟩ := intermediate_value_Icc (le_of_not_ge hsb) hc.continuousOn
      (show 0 ∈ Icc (q s) (q b) from ⟨h,hb.le⟩)
    exact (hs.trans_le hj.1).not_ge
      (hlast (show j ∈ Icc t b ∩ Z from ⟨⟨hR.1.1.trans (hs.le.trans hj.1), hj.2⟩, he⟩))

/-- If a comparison solution changes sign once, a solution positive at the endpoints
cannot have a negative excursion in a region of strictly ordered potentials.
The start of that region may depend on the point witnessing the excursion. -/
theorem oneZeroComparison {w V U p q : ℝ → ℝ} {sf : ℝ}
    (hp : Solves w U p) (hq : Solves w V q) (hcq : Continuous q)
    (hw : ∀ s, 0 < s → 0 < w s)
    (hpL : ∀ s, 0 < s → s < sf → p s < 0)
    (hpR : ∀ s, sf < s → 0 < p s) (hpZ : p sf = 0)
    (hW : Tendsto (wronskian w p q) atTop (𝓝 0))
    (htail : ∀ᶠ s in atTop, 0 < q s)
    (hstart : ∀ t, 0 < t → q t < 0 → ∃ k, 0 ≤ k ∧ k ≤ t ∧ 0 < q k ∧
      ∀ s, k < s → V s < U s) :
    ∀ t, 0 < t → 0 ≤ q t := by
  intro t ht
  by_contra! hn
  obtain ⟨k,hk,hkt,hqk,hV⟩ := hstart t ht hn
  obtain ⟨l,r,R,hkl,hlt,htr,hrR,hql,hqr,hqR,hneg,hpos⟩ :=
    crossingIntervals hcq hkt hqk.le hn htail
  have hkl' : k < l := lt_of_le_of_ne hkl (by rintro rfl; exact hqk.ne' hql)
  have hl := hk.trans_lt hkl'
  have hr := ht.trans htr
  have hR := hr.trans_le hrR
  let W := wronskian w p q
  have incr {i j : ℝ} (hi : 0 < i)
      (hs : ∀ s ∈ Ioo i j, 0 < w s * (U s - V s) * p s * q s) :
      StrictMonoOn W (Icc i j) := by
    apply increasingOnSegment
    · intro s hs'
      exact (wronskian_derivative hp hq (hi.trans_le hs'.1)).continuousAt.continuousWithinAt
    · intro s hs'
      rw [(wronskian_derivative hp hq (hi.trans hs'.1)).deriv]
      exact hs s hs'
  by_cases hRs : sf ≤ R
  · have hpp : 0 ≤ p R := by
      rcases hRs.eq_or_lt with he | hh
      · rw [← he, hpZ]
      · exact (hpR R hh).le
    have atR : 0 ≤ W R := by
      simp only [W, wronskian, hqR, zero_mul, sub_zero]
      exact mul_nonneg hpp (mul_nonneg (hw R hR).le (deriv_nonneg_right (hq.diff R hR) hqR hpos))
    have inc {b : ℝ} : StrictMonoOn W (Icc R b) := by
      apply incr hR
      intro s hs
      have hsV := hV s ((hkt.trans (htr.le.trans hrR)).trans_lt hs.1)
      exact mul_pos (mul_pos (mul_pos (hw s (hR.trans hs.1)) (sub_pos.mpr hsV))
        (hpR s (hRs.trans_lt hs.1))) (hpos s hs.1)
    have h1 : R < R+1 := by linarith
    have h2 : W R < W (R+1) := inc (left_mem_Icc.mpr h1.le) (right_mem_Icc.mpr h1.le) h1
    have : W (R+1) ≤ 0 := by
      apply ge_of_tendsto hW
      filter_upwards [eventually_ge_atTop (R+1)] with b hb
      exact (inc (b := b)).monotoneOn ⟨h1.le,hb⟩ (right_mem_Icc.mpr (h1.le.trans hb)) hb
    linarith
  · have hrs : r < sf := hrR.trans_lt (lt_of_not_ge hRs)
    have hi : StrictMonoOn W (Icc l r) := by
      apply incr hl
      intro s hs
      have hsV := hV s (hkl.trans_lt hs.1)
      have hcoef := mul_pos (hw s (hl.trans hs.1)) (sub_pos.mpr hsV)
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcoef
        (hpL s (hl.trans hs.1) (hs.2.trans hrs))) (hneg s hs)
    have hlr := hlt.trans htr
    have atL : 0 ≤ W l := by
      simp only [W, wronskian, hql, zero_mul, sub_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (hpL l hl (hlr.trans hrs)).le
        (mul_nonpos_of_nonneg_of_nonpos (hw l hl).le (deriv_nonpos_right hlr (hq.diff l hl) hql hneg))
    have atR : W r ≤ 0 := by
      simp only [W, wronskian, hqr, zero_mul, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (hpL r hr hrs).le
        (mul_nonneg (hw r hr).le (deriv_nonneg_left hlr (hq.diff r hr) hqr hneg))
    have := hi (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) hlr
    linarith

end TwoRadius
