/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! # An interval of reals differs from its interior by at most its endpoints
An order-connected set `K` of reals contains every point strictly between two of its points, so a
point of `K` that is neither its least nor its greatest point lies in its interior. Hence
`K \ interior K ⊆ {sInf K, sSup K}`, a null set for every measure vanishing on points, and
`interior K` agrees with `K` almost everywhere.

For a time `t ∈ K`, the open past `K ∩ (-∞, t)` differs from its interior part
`interior K ∩ (-∞, t)` by at most the least point of `K`. The interior part is the time hull of
the point convergence in the whole-domain form of journal Theorem 6.24
(`ConvergesWithin.exists_convergesWithinOnCompacts_tangentFlow`): the hull `I∞ ∩ (-∞, t∞)` of
the compact-interval theorem without a possible closed left endpoint of the limit interval, which
the sources may miss (main's endpoint finding, `TangentFlowLimitEndpointExample`). The two hulls
agree almost everywhere.
-/
open Set MeasureTheory Filter
open scoped Topology

namespace Set.OrdConnected

variable {K : Set ℝ}

/-- A point of an order-connected set of reals that is neither its least nor its greatest point
lies in its interior. -/
theorem mem_interior_of_not_isLeast_of_not_isGreatest (hK : K.OrdConnected) {s : ℝ}
    (hs : s ∈ K) (hl : ¬ IsLeast K s) (hg : ¬ IsGreatest K s) : s ∈ interior K := by
  obtain ⟨a, ha, has⟩ : ∃ a ∈ K, a < s := by
    by_contra h
    exact hl ⟨hs, fun a ha => not_lt.mp fun has => h ⟨a, ha, has⟩⟩
  obtain ⟨b, hb, hsb⟩ : ∃ b ∈ K, s < b := by
    by_contra h
    exact hg ⟨hs, fun b hb => not_lt.mp fun hsb => h ⟨b, hb, hsb⟩⟩
  exact mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (Ioo_mem_nhds has hsb) (Ioo_subset_Icc_self.trans (hK.out ha hb)))

/-- **An interval differs from its interior by at most its two endpoints.** -/
theorem diff_interior_subset (hK : K.OrdConnected) : K \ interior K ⊆ {sInf K, sSup K} := by
  rintro s ⟨hs, hsi⟩
  by_cases hl : IsLeast K s
  · exact Or.inl hl.csInf_eq.symm
  by_cases hg : IsGreatest K s
  · exact Or.inr hg.csSup_eq.symm
  exact absurd (hK.mem_interior_of_not_isLeast_of_not_isGreatest hs hl hg) hsi

/-- An interval differs from its interior by a null set, for every measure vanishing on points. -/
theorem measure_diff_interior (hK : K.OrdConnected) (μ : Measure ℝ) [NullSingletonClass μ] :
    μ (K \ interior K) = 0 :=
  measure_mono_null hK.diff_interior_subset ((toFinite _).measure_zero μ)

/-- The interior of an interval agrees with it almost everywhere, for every measure vanishing on
points. -/
theorem interior_ae_eq (hK : K.OrdConnected) (μ : Measure ℝ) [NullSingletonClass μ] :
    interior K =ᵐ[μ] K :=
  ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr interior_subset, measure_empty],
    hK.measure_diff_interior μ⟩

/-- **The open past and its interior part.** For a time `t` of an interval `K`, the open past
`K ∩ (-∞, t)` differs from its interior part `interior K ∩ (-∞, t)` by at most the least point
`sInf K` of `K`. -/
theorem inter_Iio_diff_interior_subset (hK : K.OrdConnected) {t : ℝ} (ht : t ∈ K) :
    (K ∩ Iio t) \ (interior K ∩ Iio t) ⊆ {sInf K} := by
  rintro s ⟨⟨hs, hst⟩, hsi⟩
  by_cases hl : IsLeast K s
  · exact hl.csInf_eq.symm
  refine absurd ⟨hK.mem_interior_of_not_isLeast_of_not_isGreatest hs hl fun hg => ?_, hst⟩ hsi
  exact lt_irrefl s (hst.trans_le (hg.2 ht))

/-- The open past of a time in an interval differs from its interior part by a null set, for
every measure vanishing on points. -/
theorem measure_inter_Iio_diff_interior (hK : K.OrdConnected) (μ : Measure ℝ)
    [NullSingletonClass μ] (t : ℝ) : μ ((K ∩ Iio t) \ (interior K ∩ Iio t)) = 0 :=
  measure_mono_null (t := K \ interior K) (fun _ hs => ⟨hs.1.1, fun hi => hs.2 ⟨hi, hs.1.2⟩⟩)
    (hK.measure_diff_interior μ)

/-- **The two time hulls agree almost everywhere.** The interior part `interior K ∩ (-∞, t)` of
the open past of `t` in an interval `K` agrees almost everywhere with the open past
`K ∩ (-∞, t)`, for every measure vanishing on points. -/
theorem interior_inter_Iio_ae_eq (hK : K.OrdConnected) (μ : Measure ℝ) [NullSingletonClass μ]
    (t : ℝ) : interior K ∩ Iio t =ᵐ[μ] K ∩ Iio t :=
  ae_eq_set.mpr ⟨by
    rw [sdiff_eq_empty.mpr (inter_subset_inter_left _ interior_subset), measure_empty],
    hK.measure_inter_Iio_diff_interior μ t⟩

end Set.OrdConnected
