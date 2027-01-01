/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceFullExtensionLaws
import RicciFlow.Bamler.MetricFlow.CorrespondenceConstant
import RicciFlow.Bamler.MetricFlow.CorrespondenceDiagonal
import RicciFlow.Bamler.MetricFlow.ComparisonReindex
/-! # The full extension of a correspondence that misses an actual time
A consumer of journal Remark 6.2 in the form `convergesWithin_fullExtension_iff`, addressing the
third worker's request for a non-vacuous instance. Take the constant sequence of a metric flow
pair `Q` and its trivial correspondence with one actual time `t₀` removed from the ambient time
set (`puncturedCorrespondence`). This correspondence embeds no flow at `t₀`. Its full extension
embeds every flow at `t₀`, in its own gap-union component.

The constant sequence converges within the full extension
(`convergesWithin_fullExtension_punctured`). It does so uniformly over a retained set `J` exactly
when `J` avoids `t₀`, as within the punctured correspondence: at `t₀` the sources and the limit lie
in different gap-union components, at distance at least one. So the extension makes `t₀` an actual
embedding time, yet the convergence behavior is unchanged, as Remark 6.2 asserts.
`onePoint_fullExtension_punctured` is the concrete instance of the one-point pair over `[0, 1]`
punctured at `0`.
-/
open MeasureTheory Set Filter
open scoped ENNReal Topology
universe u
noncomputable section

namespace Bamler.MetricFlowPair.FullExtensionExample
open MetricFlow MetricFlow.Correspondence

variable {K : Set ℝ} (Q : MetricFlowPair.{u} K) (t₀ : ℝ)

/-- The trivial correspondence of the constant sequence of `Q`, with the time `t₀` removed from
its ambient time set. -/
def puncturedCorrespondence :
    Correspondence.{u, u} (fun _ : Option ℕ => Q.flow) (Q.times \ {t₀}) :=
  ((constant Q.flow Unit).restrictTime (sdiff_subset : Q.times \ {t₀} ⊆ Q.times)).reindex
    fun _ => ()

/-- The punctured correspondence embeds no flow at `t₀`. -/
theorem not_mem_puncturedCorrespondence_times (o : Option ℕ) :
    t₀ ∉ (puncturedCorrespondence Q t₀).times o := fun h => h.2.2 rfl

/-- The full extension of the punctured correspondence embeds every flow at every actual time, in
particular at `t₀` when it is an actual time. -/
theorem mem_fullExtension_puncturedCorrespondence_times (ht₀ : t₀ ∈ Q.times) (o : Option ℕ) :
    t₀ ∈ ((puncturedCorrespondence Q t₀).fullExtension
      (subset_union_left : Q.times \ {t₀} ⊆ (Q.times \ {t₀}) ∪ K)).times o :=
  ⟨ht₀, Or.inr (Q.subset ht₀)⟩

/-- The constant sequence converges to `Q` within the punctured correspondence, uniformly over
every retained set avoiding `t₀`. -/
theorem convergesWithin_puncturedCorrespondence {J : Set ℝ} (hJ : J ⊆ Q.times \ {t₀}) :
    ConvergesWithin (fun _ : Option ℕ => Q) (puncturedCorrespondence Q t₀) J := by
  refine (convergesWithin_iff _ _ _).mpr ⟨?_, ?_⟩
  · refine measure_mono_null (fun t ht => ?_)
      (measure_union_null Q.null_compl (measure_singleton t₀))
    by_cases h : t ∈ Q.times
    · exact Or.inr (by_contra fun hne => ht.2 ⟨h, hne⟩)
    · exact Or.inl ⟨ht.1, h⟩
  · refine tendsto_const_nhds.congr fun n => ?_
    refine ((fDistanceWithin_reindex (C := (constant Q.flow Unit).restrictTime
      (sdiff_subset : Q.times \ {t₀} ⊆ Q.times)) (fun _ : Option ℕ => ())
      (a := some n) (b := none)).trans ?_).symm
    exact fDistanceWithin_self_of_null_compl _ () _ (fun s hs => ⟨(hJ hs).1, hJ hs⟩)
      (measure_mono_null (fun s hs => (hs.2 ⟨hs.1.1, hs.1⟩).elim) measure_empty)

/-- **Journal Remark 6.2, non-vacuously.** Within the full extension of the punctured
correspondence, the constant sequence converges to `Q` uniformly over a retained set `J` exactly
when `J` avoids `t₀`, as within the punctured correspondence itself. -/
theorem convergesWithin_fullExtension_punctured_iff {J : Set ℝ} :
    ConvergesWithin (fun _ : Option ℕ => Q) ((puncturedCorrespondence Q t₀).fullExtension
      (subset_union_left : Q.times \ {t₀} ⊆ (Q.times \ {t₀}) ∪ K)) J ↔ J ⊆ Q.times \ {t₀} := by
  rw [convergesWithin_fullExtension_iff]
  refine ⟨fun h => ?_, convergesWithin_puncturedCorrespondence Q t₀⟩
  obtain ⟨n, hn⟩ := h.2.1.exists
  exact fun t ht => (hn ht).1.2

/-- **Journal Remark 6.2, non-vacuously.** If `t₀` is an actual time of `Q`, the full extension
embeds the limit at `t₀`, where the punctured correspondence does not. The constant sequence
converges within the full extension. It does not converge there uniformly over `{t₀}`, because the
sources and the limit lie in different gap-union components at `t₀`. -/
theorem convergesWithin_fullExtension_punctured (ht₀ : t₀ ∈ Q.times) :
    t₀ ∉ (puncturedCorrespondence Q t₀).times none ∧
      t₀ ∈ ((puncturedCorrespondence Q t₀).fullExtension
        (subset_union_left : Q.times \ {t₀} ⊆ (Q.times \ {t₀}) ∪ K)).times none ∧
      ConvergesWithin (fun _ : Option ℕ => Q) ((puncturedCorrespondence Q t₀).fullExtension
        (subset_union_left : Q.times \ {t₀} ⊆ (Q.times \ {t₀}) ∪ K)) ∅ ∧
      ¬ ConvergesWithin (fun _ : Option ℕ => Q) ((puncturedCorrespondence Q t₀).fullExtension
        (subset_union_left : Q.times \ {t₀} ⊆ (Q.times \ {t₀}) ∪ K)) {t₀} :=
  ⟨not_mem_puncturedCorrespondence_times Q t₀ none,
    mem_fullExtension_puncturedCorrespondence_times Q t₀ ht₀ none,
    (convergesWithin_fullExtension_punctured_iff Q t₀).mpr (empty_subset _),
    fun h => ((convergesWithin_fullExtension_punctured_iff Q t₀).mp h rfl).2 rfl⟩

/-- The ambient slices of the punctured correspondence are the complete flow slices. -/
instance puncturedCorrespondence_completeSpace (t : (Q.times \ {t₀} : Set ℝ)) :
    CompleteSpace ((puncturedCorrespondence Q t₀).Space t) :=
  Q.flow.complete _

/-- The ambient slices of the punctured correspondence are the separable flow slices. -/
instance puncturedCorrespondence_separableSpace (t : (Q.times \ {t₀} : Set ℝ)) :
    TopologicalSpace.SeparableSpace ((puncturedCorrespondence Q t₀).Space t) :=
  Q.flow.separable _

/-- The ambient slices of the full extension of the punctured correspondence are complete and
separable, by the gap-union fibre instances. -/
theorem fullExtension_puncturedCorrespondence_space
    (t : ((Q.times \ {t₀}) ∪ K : Set ℝ)) :
    CompleteSpace (((puncturedCorrespondence Q t₀).fullExtension
        (subset_union_left : Q.times \ {t₀} ⊆ (Q.times \ {t₀}) ∪ K)).Space t) ∧
      TopologicalSpace.SeparableSpace (((puncturedCorrespondence Q t₀).fullExtension
        (subset_union_left : Q.times \ {t₀} ⊆ (Q.times \ {t₀}) ∪ K)).Space t) :=
  ⟨inferInstance, inferInstance⟩

/-- The point-mass conjugate heat flow of the one-point flow. -/
def onePointConjugate (S : Set ℝ) : (onePoint S).ConjugateHeatFlow where
  probability _ := (Measure.dirac PUnit.unit).toProbabilityMeasure
  reproduction _ _ _ := Measure.bind_dirac.symm

/-- The point mass on the point has full support. -/
theorem support_dirac_unit : (Measure.dirac PUnit.unit : Measure PUnit).support = univ := by
  apply eq_univ_of_forall
  intro x
  cases x
  apply (Measure.mem_support_iff_forall PUnit.unit).mpr
  intro U hU
  rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
  exact zero_lt_one

/-- The one-point pair over `[0, 1]`, defined at every time. -/
abbrev onePointPair : MetricFlowPair (Icc (0 : ℝ) 1) :=
  ofConjugateHeatFlow (onePoint _) (onePointConjugate _) fun _ => support_dirac_unit

/-- **The concrete instance.** Puncture the one-point pair over `[0, 1]` at `0`. The full
extension embeds the limit at `0`, where the punctured correspondence does not. The constant
sequence converges within the full extension uniformly over `(0, 1]`, but not over `[0, 1]`. -/
theorem onePoint_fullExtension_punctured :
    (0 : ℝ) ∉ (puncturedCorrespondence onePointPair 0).times none ∧
      (0 : ℝ) ∈ ((puncturedCorrespondence onePointPair 0).fullExtension
        (subset_union_left : Icc (0 : ℝ) 1 \ {0} ⊆ (Icc 0 1 \ {0}) ∪ Icc 0 1)).times none ∧
      ConvergesWithin (fun _ : Option ℕ => onePointPair)
        ((puncturedCorrespondence onePointPair 0).fullExtension
          (subset_union_left : Icc (0 : ℝ) 1 \ {0} ⊆ (Icc 0 1 \ {0}) ∪ Icc 0 1)) (Ioc 0 1) ∧
      ¬ ConvergesWithin (fun _ : Option ℕ => onePointPair)
        ((puncturedCorrespondence onePointPair 0).fullExtension
          (subset_union_left : Icc (0 : ℝ) 1 \ {0} ⊆ (Icc 0 1 \ {0}) ∪ Icc 0 1)) (Icc 0 1) := by
  have h₀ : (0 : ℝ) ∈ onePointPair.times := ⟨le_rfl, zero_le_one⟩
  refine ⟨not_mem_puncturedCorrespondence_times _ _ none,
    mem_fullExtension_puncturedCorrespondence_times _ _ h₀ none,
    (convergesWithin_fullExtension_punctured_iff _ _).mpr fun t ht => ⟨Ioc_subset_Icc_self ht,
      ht.1.ne'⟩, fun h => ?_⟩
  exact ((convergesWithin_fullExtension_punctured_iff _ _).mp h h₀).2 rfl
end Bamler.MetricFlowPair.FullExtensionExample
