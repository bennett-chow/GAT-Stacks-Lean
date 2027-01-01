/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeGapInterpolationFTC

/-! # A concrete derivative for compact-gap interpolation

At right accumulation points use the given retained derivative. Elsewhere use
the secant to the next strictly later retained time. Its integrability is the
sole integration input in the final FTC.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The candidate right derivative determined by the retained derivative `d`
and the actual affine slopes of the canonical interpolant. -/
def timeGapInterpolateDerivative (S : Set ℝ) (F d : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if t ∈ closure (S ∩ Ioi t) then d t else
    (F (sInf (S ∩ Ioi t)) - F (timeGapLeft S t)) /
      (sInf (S ∩ Ioi t) - timeGapLeft S t)

@[simp] theorem timeGapInterpolateDerivative_of_accumulation {S : Set ℝ}
    {F d : ℝ → ℝ} {t : ℝ} (ht : t ∈ closure (S ∩ Ioi t)) :
    timeGapInterpolateDerivative S F d t = d t := by
  simp only [timeGapInterpolateDerivative, ite_eq_left ht]

/-- A half-open complementary interval contains no right accumulation time. -/
theorem timeGap_not_accumulation_on_halfOpenGap {S : Set ℝ} {l r t : ℝ}
    (hgap : Disjoint S (Ioo l r)) (ht : t ∈ Ico l r) :
    t ∉ closure (S ∩ Ioi t) := by
  intro hacc
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hacc (r - t) (sub_pos.mpr ht.2)
  have hvr : v < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv.2)] at hdist
    linarith
  exact (Set.disjoint_left.mp hgap hv.1) ⟨ht.1.trans_lt hv.2, hvr⟩

/-- The next strictly later retained time on a half-open gap is its right
endpoint, even when the current time is the retained left endpoint. -/
theorem timeGap_next_eq_on_halfOpenGap {S : Set ℝ} {l r t : ℝ}
    (hr : r ∈ S) (hgap : Disjoint S (Ioo l r)) (ht : t ∈ Ico l r) :
    sInf (S ∩ Ioi t) = r := by
  apply IsLeast.csInf_eq
  refine ⟨⟨hr, ht.2⟩, ?_⟩
  intro v hv
  by_contra hrv
  exact (Set.disjoint_left.mp hgap hv.1) ⟨ht.1.trans_lt hv.2, lt_of_not_ge hrv⟩

/-- The concrete derivative equals the secant at every point of every actual
half-open complementary interval. -/
theorem timeGapInterpolateDerivative_on_halfOpenGap {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} {l r t : ℝ} (hl : l ∈ S) (hr : r ∈ S)
    (hgap : Disjoint S (Ioo l r)) (ht : t ∈ Ico l r) :
    timeGapInterpolateDerivative S F d t = (F r - F l) / (r - l) := by
  have hleft : timeGapLeft S t = l := by
    rcases eq_or_lt_of_le ht.1 with hlt | hlt
    · subst t
      exact timeGapLeft_eq_self hS hl
    · exact (timeGap_endpoints_on_gap hS hl hr hgap ⟨hlt, ht.2⟩).1
  simp only [timeGapInterpolateDerivative,
    ite_eq_right (timeGap_not_accumulation_on_halfOpenGap hgap ht),
    timeGap_next_eq_on_halfOpenGap hr hgap ht, hleft]

/-- The concrete candidate is the actual right derivative everywhere in the
interior. All derivatives of the interpolation are proved, not assumed. -/
theorem timeGapInterpolate_hasDerivWithinAt_canonical {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hd : ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) → HasDerivWithinAt F (d t) S t)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivWithinAt (timeGapInterpolate S F) (timeGapInterpolateDerivative S F d t)
      (Ioi t) t := by
  rcases timeGap_accumulation_or_halfOpenGap hS ha hb ht with htacc | hgap
  · rw [timeGapInterpolateDerivative_of_accumulation htacc]
    exact timeGapInterpolate_hasDerivWithinAt_right_accumulation hS
      (closure_minimal inter_subset_left hS.isClosed htacc) htacc (hd t ht htacc)
  · obtain ⟨l, hl, r, hr, hlr, hdisj, htr⟩ := hgap
    rw [timeGapInterpolateDerivative_on_halfOpenGap hS hl hr hdisj htr]
    exact timeGapInterpolate_hasDerivWithinAt_halfOpenGap hS hl hr hlr hdisj htr

/-- Integrability of the actual canonical right derivative gives FTC for the
retained endpoint values. Continuity and gap derivatives are constructed from
the original retained function; no gap cover or absolute continuity is input. -/
theorem timeGapInterpolate_integral_canonical_derivative {S : Set ℝ} (hS : IsCompact S)
    {F d : ℝ → ℝ} {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (hF : ContinuousOn F S)
    (hd : ∀ t ∈ Ioo a b, t ∈ closure (S ∩ Ioi t) → HasDerivWithinAt F (d t) S t)
    (hint : IntervalIntegrable (timeGapInterpolateDerivative S F d) volume a b) :
    ∫ t in a..b, timeGapInterpolateDerivative S F d t = F b - F a := by
  simpa only [timeGapInterpolate_of_mem ha, timeGapInterpolate_of_mem hb] using
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (timeGapInterpolate_continuousOn hS ha hb hF)
      (fun _ ht => timeGapInterpolate_hasDerivWithinAt_canonical hS ha hb hd ht) hint

end RicciFlow.VolumeDichotomy
