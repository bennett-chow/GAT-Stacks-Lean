/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Support
/-! # Subsets of measure zero and of full measure
Journal Definition 3.19. A subset `S ⊂ 𝒳_t` has measure zero if `μ_t(S) = 0` for one, and
therefore any, conjugate heat flow defined at a later time. We define it through the backward
kernels from later points, which are all mutually absolutely continuous, and prove that it is
independent of the later point and agrees with the condition for any conjugate heat flow on the
flow. Subsets need not be measurable. At a time with no later time the condition is vacuous.
-/
open MeasureTheory ProbabilityTheory Set
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- Journal Definition 3.19: `S ⊂ 𝒳_t` is a subset of measure zero if every backward kernel
from a strictly later point gives it measure zero. -/
def IsMeasureZeroSubset (t : I) (S : Set (F.Slice t)) : Prop :=
  ∀ (s : I) (hts : t < s) (y : F.Slice s), F.kernel t s hts.le y S = 0

/-- Journal Definition 3.19: `S ⊂ 𝒳_t` is a subset of full measure if its complement in the
slice has measure zero. -/
def IsFullMeasureSubset (t : I) (S : Set (F.Slice t)) : Prop :=
  F.IsMeasureZeroSubset t Sᶜ

variable {F}

/-- Measure zero is independent of the later point: one later backward kernel suffices. -/
theorem isMeasureZeroSubset_iff_exists {t : I} {S : Set (F.Slice t)} {s : I} (hts : t < s)
    (y : F.Slice s) : F.IsMeasureZeroSubset t S ↔ F.kernel t s hts.le y S = 0 := by
  refine ⟨fun h => h s hts y, fun h r htr z => ?_⟩
  exact kernel_absolutelyContinuous_varying_time F t r s htr hts z y h

/-- Journal Definition 3.19, "for one (and therefore any) conjugate heat flow": for a conjugate
heat flow on the flow and a strictly later time, `μ_t(S) = 0` exactly when `S` has measure zero.
-/
theorem ConjugateHeatFlow.measure_eq_zero_iff_isMeasureZeroSubset (μ : F.ConjugateHeatFlow)
    {t s : I} (hts : t < s) (S : Set (F.Slice t)) :
    (μ.probability t : Measure (F.Slice t)) S = 0 ↔ F.IsMeasureZeroSubset t S := by
  constructor
  · intro h
    set M := toMeasurable (μ.probability t : Measure (F.Slice t)) S
    have hM : (μ.probability t : Measure (F.Slice t)) M = 0 := by
      rw [measure_toMeasurable]; exact h
    rw [μ.reproduction t s hts.le, Measure.bind_apply (measurableSet_toMeasurable _ _)
      (by fun_prop)] at hM
    have hae := (lintegral_eq_zero_iff ((F.kernel t s hts.le).measurable_coe
      (measurableSet_toMeasurable _ _))).mp hM
    obtain ⟨y, hy⟩ := hae.exists
    exact (isMeasureZeroSubset_iff_exists hts y).mpr
      (measure_mono_null (subset_toMeasurable _ _) hy)
  · intro h
    obtain ⟨y⟩ := (μ.probability s).nonempty
    set M := toMeasurable (F.kernel t s hts.le y) S
    have hMy : F.kernel t s hts.le y M = 0 := by
      rw [measure_toMeasurable]; exact h s hts y
    refine measure_mono_null (subset_toMeasurable (F.kernel t s hts.le y) S) ?_
    rw [μ.reproduction t s hts.le, Measure.bind_apply (measurableSet_toMeasurable _ _)
      (by fun_prop)]
    refine (lintegral_eq_zero_iff ((F.kernel t s hts.le).measurable_coe
      (measurableSet_toMeasurable _ _))).mpr (Filter.Eventually.of_forall fun z => ?_)
    exact kernel_absolutelyContinuous_varying_time F t s s hts hts z y hMy

/-- Journal Definition 3.19 for full measure: for a conjugate heat flow and a later time,
`S` has full measure exactly when `μ_t(𝒳_t \ S) = 0`. -/
theorem ConjugateHeatFlow.measure_compl_eq_zero_iff_isFullMeasureSubset
    (μ : F.ConjugateHeatFlow) {t s : I} (hts : t < s) (S : Set (F.Slice t)) :
    (μ.probability t : Measure (F.Slice t)) Sᶜ = 0 ↔ F.IsFullMeasureSubset t S :=
  μ.measure_eq_zero_iff_isMeasureZeroSubset hts Sᶜ

/-- Subsets of measure zero are closed under passing to subsets. -/
theorem IsMeasureZeroSubset.mono {t : I} {S T : Set (F.Slice t)}
    (h : F.IsMeasureZeroSubset t T) (hST : S ⊆ T) : F.IsMeasureZeroSubset t S :=
  fun s hts y => measure_mono_null hST (h s hts y)

/-- The empty set has measure zero, and the whole slice has full measure. -/
theorem isMeasureZeroSubset_empty (t : I) : F.IsMeasureZeroSubset t ∅ :=
  fun _ _ _ => measure_empty

theorem isFullMeasureSubset_univ (t : I) : F.IsFullMeasureSubset t univ := by
  rw [IsFullMeasureSubset, compl_univ]
  exact isMeasureZeroSubset_empty t

/-- A finite union of subsets of measure zero has measure zero. -/
theorem IsMeasureZeroSubset.union {t : I} {S T : Set (F.Slice t)}
    (hS : F.IsMeasureZeroSubset t S) (hT : F.IsMeasureZeroSubset t T) :
    F.IsMeasureZeroSubset t (S ∪ T) :=
  fun s hts y => measure_union_null (hS s hts y) (hT s hts y)

/-- Before a later nonempty slice, the intrinsic support is contained in every closed subset of
full measure. -/
theorem sliceSupport_subset_of_isFullMeasureSubset {t s : I} (hts : t < s) [Nonempty (F.Slice s)]
    {S : Set (F.Slice t)} (hS : IsClosed S) (h : F.IsFullMeasureSubset t S) :
    F.sliceSupport t ⊆ S := by
  obtain ⟨y⟩ := ‹Nonempty (F.Slice s)›
  rw [sliceSupport_eq_kernel_support F t s hts y]
  exact Measure.support_subset_of_isClosed hS (mem_ae_iff.mpr (h s hts y))
end Bamler.MetricFlow
