/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeasureZeroSubsets
/-! # Subsets of measure zero under restriction of the time set

Journal Definition 3.19 allows the conjugate heat flow to be defined on a metric flow
`𝒳_{I'}` over a subset `I' ⊂ I` of the times. Restriction does not change the notion: at a time
of `I'` that has a later time in `I'`, a subset has measure zero for the restricted flow
exactly when it has measure zero for the original flow
(`isMeasureZeroSubset_restrict_iff`). Hence `μ_t(S) = 0` for a conjugate heat flow `μ` on the
restricted flow exactly when `S` has measure zero in the original flow
(`ConjugateHeatFlow.measure_eq_zero_iff_isMeasureZeroSubset_restrict`).
-/
open MeasureTheory Set
universe u
namespace Bamler.MetricFlow
variable {I J : Set ℝ} {F : MetricFlow.{u} I}

/-- At a time with a later time of nonempty slice in `J`, measure zero for the restricted flow is
measure zero for the original flow. -/
theorem isMeasureZeroSubset_restrict_iff (hJI : J ⊆ I) {t s : J} (hts : t < s)
    [Nonempty ((F.restrict hJI).Slice s)] (S : Set ((F.restrict hJI).Slice t)) :
    (F.restrict hJI).IsMeasureZeroSubset t S ↔ F.IsMeasureZeroSubset ⟨t, hJI t.2⟩ S := by
  obtain ⟨y⟩ := ‹Nonempty ((F.restrict hJI).Slice s)›
  have hts' : (⟨t, hJI t.2⟩ : I) < ⟨s, hJI s.2⟩ := hts
  exact (isMeasureZeroSubset_iff_exists hts y).trans (isMeasureZeroSubset_iff_exists hts' y).symm

/-- At a time with a later time of nonempty slice in `J`, full measure for the restricted flow is
full measure for the original flow. -/
theorem isFullMeasureSubset_restrict_iff (hJI : J ⊆ I) {t s : J} (hts : t < s)
    [Nonempty ((F.restrict hJI).Slice s)] (S : Set ((F.restrict hJI).Slice t)) :
    (F.restrict hJI).IsFullMeasureSubset t S ↔ F.IsFullMeasureSubset ⟨t, hJI t.2⟩ S :=
  isMeasureZeroSubset_restrict_iff hJI hts Sᶜ

/-- **Journal Definition 3.19 for `I' ⊂ I`.** For a conjugate heat flow on the restriction of
the flow to `J` and a time with a later time in `J`, `μ_t(S) = 0` exactly when `S` has measure
zero in the original flow. -/
theorem ConjugateHeatFlow.measure_eq_zero_iff_isMeasureZeroSubset_restrict (hJI : J ⊆ I)
    (μ : (F.restrict hJI).ConjugateHeatFlow) {t s : J} (hts : t < s)
    (S : Set ((F.restrict hJI).Slice t)) :
    (μ.probability t : Measure ((F.restrict hJI).Slice t)) S = 0 ↔
      F.IsMeasureZeroSubset ⟨t, hJI t.2⟩ S := by
  have : Nonempty ((F.restrict hJI).Slice s) := (μ.probability s).nonempty
  rw [μ.measure_eq_zero_iff_isMeasureZeroSubset hts S]
  exact isMeasureZeroSubset_restrict_iff hJI hts S

/-- **Journal Definition 3.19 for `I' ⊂ I`, full measure.** For a conjugate heat flow on the
restriction of the flow to `J` and a time with a later time in `J`, `μ_t(𝒳_t \ S) = 0` exactly
when `S` has full measure in the original flow. -/
theorem ConjugateHeatFlow.measure_compl_eq_zero_iff_isFullMeasureSubset_restrict (hJI : J ⊆ I)
    (μ : (F.restrict hJI).ConjugateHeatFlow) {t s : J} (hts : t < s)
    (S : Set ((F.restrict hJI).Slice t)) :
    (μ.probability t : Measure ((F.restrict hJI).Slice t)) Sᶜ = 0 ↔
      F.IsFullMeasureSubset ⟨t, hJI t.2⟩ S :=
  μ.measure_eq_zero_iff_isMeasureZeroSubset_restrict hJI hts Sᶜ

end Bamler.MetricFlow
