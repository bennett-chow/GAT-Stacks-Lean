/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationContinuity
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Fundamental theorem of calculus across compact time gaps

The candidate derivative is specified by the derivative of the retained values
at right accumulation points and by secant slopes on half-open gaps. No
derivative or absolute continuity of the interpolant is an input.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A retained time that is not a right accumulation point starts a genuine
complementary interval whenever there is a later retained time. -/
theorem timeGap_exists_after_not_accumulation {S : Set ℝ} (hS : IsCompact S)
    {t b : ℝ} (hb : b ∈ S) (htb : t < b)
    (hnotacc : t ∉ closure (S ∩ Ioi t)) :
    ∃ r ∈ S, t < r ∧ Disjoint S (Ioo t r) := by
  have hex : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ S ∩ Ioi t, δ ≤ dist t v := by
    by_contra h
    push Not at h
    exact hnotacc (Metric.mem_closure_iff.mpr h)
  obtain ⟨δ, hδ, hsep⟩ := hex
  let u := (t + min b (t + δ)) / 2
  have htu : t < u := by
    dsimp [u]
    have hh : t < min b (t + δ) := lt_min htb (by linarith)
    linarith
  have hub : u < b := by
    dsimp [u]
    have hh := min_le_left b (t + δ)
    linarith
  have huδ : u < t + δ := by
    dsimp [u]
    have hh := min_le_right b (t + δ)
    linarith
  have hr := timeGapRight_isLeast hS hb hub.le
  refine ⟨timeGapRight S u, hr.1.1, htu.trans_le hr.1.2, ?_⟩
  apply Set.disjoint_left.mpr
  intro v hv htv
  by_cases huv : u ≤ v
  · exact (not_lt_of_ge (hr.2 ⟨hv, huv⟩)) htv.2
  · have hsep' := hsep v ⟨hv, htv.1⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htv.1)] at hsep'
    linarith

/-- Every interior time is either a right accumulation time of the retained
set or lies in a canonical half-open complementary interval. -/
theorem timeGap_accumulation_or_halfOpenGap {S : Set ℝ} (hS : IsCompact S)
    {a b t : ℝ} (ha : a ∈ S) (hb : b ∈ S) (ht : t ∈ Ioo a b) :
    t ∈ closure (S ∩ Ioi t) ∨
      ∃ l ∈ S, ∃ r ∈ S, l < r ∧ Disjoint S (Ioo l r) ∧ t ∈ Ico l r := by
  by_cases hacc : t ∈ closure (S ∩ Ioi t)
  · exact Or.inl hacc
  right
  by_cases htS : t ∈ S
  · obtain ⟨r, hrS, htr, hgap⟩ :=
      timeGap_exists_after_not_accumulation hS hb ht.2 hacc
    exact ⟨t, htS, r, hrS, htr, hgap, le_rfl, htr⟩
  · obtain ⟨hlS, hrS, _, _, _, _⟩ := timeGap_bracket hS ha hb ⟨ht.1.le, ht.2.le⟩
    obtain ⟨hlt, htr⟩ := timeGap_strict_bracket hS ha hb ⟨ht.1.le, ht.2.le⟩ htS
    exact ⟨timeGapLeft S t, hlS, timeGapRight S t, hrS, hlt.trans htr,
      timeGap_open_disjoint hS ha hb ⟨ht.1.le, ht.2.le⟩, hlt.le, htr⟩

/-- The right derivative at the left endpoint of a gap is its secant slope.
Together with the ordinary interior derivative, this covers its half-open gap. -/
theorem timeGapInterpolate_hasDerivWithinAt_halfOpenGap {S : Set ℝ} (hS : IsCompact S)
    {F : ℝ → ℝ} {l r s : ℝ} (hl : l ∈ S) (hr : r ∈ S) (hlr : l < r)
    (hgap : Disjoint S (Ioo l r)) (hs : s ∈ Ico l r) :
    HasDerivWithinAt (timeGapInterpolate S F) ((F r - F l) / (r - l)) (Ioi s) s := by
  rcases eq_or_lt_of_le hs.1 with hsl | hls
  · subst s
    apply (timeGapAffine_hasDerivAt F l).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hlr)] with u hlu hur
      exact timeGapInterpolate_on_gap hS hl hr hgap ⟨hlu, hur⟩
    · rw [timeGapInterpolate_of_mem hl]
      dsimp [timeGapAffine]
      have hden : r - l ≠ 0 := ne_of_gt (sub_pos.mpr hlr)
      field_simp
      ring
  · exact (timeGapInterpolate_hasDerivAt_gap hS hl hr hgap ⟨hls, hs.2⟩).hasDerivWithinAt

/-- FTC for the actual affine interpolation. The hypotheses on `g` specify
only retained-set derivatives and algebraic gap slopes. Integrability then
gives the identity for the original endpoint values, including `a=b`. -/
theorem timeGapInterpolate_integral_eq_sub {S : Set ℝ} (hS : IsCompact S)
    {F g : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (hF : ContinuousOn F S)
    (hacc : ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) → HasDerivWithinAt F (g t) S t)
    (hslopes : ∀ l ∈ S, ∀ r ∈ S, l < r → Disjoint S (Ioo l r) →
      ∀ t ∈ Ico l r, t ∈ Ioo a b → g t = (F r - F l) / (r - l))
    (hg : IntervalIntegrable g volume a b) :
    ∫ t in a..b, g t = F b - F a := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivWithinAt (timeGapInterpolate S F) (g t) (Ioi t) t := by
    rcases timeGap_accumulation_or_halfOpenGap hS ha hb ht with htacc | hgap
    · have htS : t ∈ S := closure_minimal inter_subset_left hS.isClosed htacc
      exact timeGapInterpolate_hasDerivWithinAt_right_accumulation hS htS htacc
        (hacc t ht htacc)
    · obtain ⟨l, hl, r, hr, hlr, hdisj, htr⟩ := hgap
      rw [hslopes l hl r hr hlr hdisj t htr ht]
      exact timeGapInterpolate_hasDerivWithinAt_halfOpenGap hS hl hr hlr hdisj htr
  simpa only [timeGapInterpolate_of_mem ha, timeGapInterpolate_of_mem hb] using
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (timeGapInterpolate_continuousOn hS ha hb hF) hd hg

end RicciFlow.VolumeDichotomy
