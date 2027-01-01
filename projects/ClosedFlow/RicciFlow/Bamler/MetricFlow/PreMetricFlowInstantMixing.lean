/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PreMetricFlowCompletion
import RicciFlow.Bamler.MetricFlow.PairSingletonTerminalExtension

/-!
# Instant mixing on incomplete slices

`PreMetricFlow.instantMixing I X μ` is `MetricFlow.instantMixing` without completeness of `X`:
every slice is `X`, the equal-time kernel is the identity, and between distinct times every
backward row is the probability `μ`. With a complete `X` its metric flow is
`MetricFlow.instantMixing` (`toMetricFlow_instantMixing`).

For a point mass `μ` the flow is `H`-concentrated for every `H`
(`isHConcentrated_instantMixing_dirac`). The slice-wise completion of
`PreMetricFlowCompletion.lean` is computed on the points added by completion: between distinct
times the completed rows are all `μ` pushed to the completed slice. That computation, and the
row formula it uses, compare a measure on `X` with measures on the slices
`(instantMixing I X μ).Slice s`, which are `X` only after unfolding `instantMixing`. They are
therefore private steps of the non-vacuity theorem.

`exists_isHConcentrated_two_time_not_completeSpace` is the resulting non-vacuity statement with
nontrivial kernels, complementing `exists_not_completeSpace_slice` (one time, identity kernel).
-/

open MeasureTheory ProbabilityTheory Set Function TopologicalSpace
open scoped ENNReal NNReal

universe u

namespace Bamler.PreMetricFlow

section InstantMixing

variable (I : Set ℝ) (X : Type u) [MetricSpace X] [SeparableSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Instant mixing to a probability `μ` on a separable Borel metric space `X`, complete or not:
the kernel `MetricFlow.mixingKernel` is the identity at equal times and has constant rows `μ`
between distinct times. Every strict-past heat flow is constant, so the Gaussian law holds. -/
noncomputable def instantMixing : PreMetricFlow.{u} I where
  Slice _ := X
  metric _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s t _ := MetricFlow.mixingKernel I X μ s t
  markov _ _ _ := inferInstance
  kernel_refl t := by simp [MetricFlow.mixingKernel]
  kernel_comp r s t hrs hst := by
    by_cases hrs' : r = s
    · subst s
      simp [MetricFlow.mixingKernel]
    · by_cases hst' : s = t
      · subst t
        simp [MetricFlow.mixingKernel]
      · have hrt : r ≠ t := by
          intro heq
          subst t
          exact hrs' (le_antisymm hrs hst)
        simp [MetricFlow.mixingKernel, hrs', hst', hrt]
  gaussian_regularization s t hst _ u _ _ _ := by
    left
    refine ⟨∫ y, u y ∂μ, fun x => ?_⟩
    simp [MetricFlow.mixingKernel, ne_of_lt hst]

/-- With complete slices, instant mixing is the metric flow `MetricFlow.instantMixing`. -/
theorem toMetricFlow_instantMixing [CompleteSpace X] :
    (instantMixing I X μ).toMetricFlow (complete := fun _ => ‹CompleteSpace X›) =
      MetricFlow.instantMixing I X μ :=
  rfl

variable {I X μ}

/-- Between distinct times every backward row of instant mixing is `μ`. -/
private theorem instantMixing_kernel_of_ne {s t : I} (hst : s ≤ t) (hne : s ≠ t)
    (x : (instantMixing I X μ).Slice t) : (instantMixing I X μ).kernel s t hst x = μ := by
  revert x
  change ∀ x : X, MetricFlow.mixingKernel I X μ s t x = μ
  intro x
  rw [MetricFlow.mixingKernel, ite_eq_right hne, Kernel.const_apply]

/-- Between distinct times, the completion of instant mixing has the row `μ`, pushed to the
completed slice, at every point of the completed later slice, including the points added by
completion. The extended rows are computed by their uniqueness. -/
private theorem completion_kernel_instantMixing {s t : I} (hst : s ≤ t) (hne : s ≠ t)
    (x : (instantMixing I X μ).CompletedSlice t) :
    (instantMixing I X μ).completion.kernel s t hst x =
      μ.map ((instantMixing I X μ).toCompletion s) := by
  have h := (instantMixing I X μ).eq_completionKernelProbability_of_continuous s t hst
    (μ := fun _ => ProbabilityMeasure.map (⟨μ, inferInstance⟩ : ProbabilityMeasure X)
      ((instantMixing I X μ).toCompletion s))
    continuous_const (fun y => ?_)
  · change (((instantMixing I X μ).completionKernelProbability s t hst x :
      ProbabilityMeasure ((instantMixing I X μ).CompletedSlice s)) :
        Measure ((instantMixing I X μ).CompletedSlice s)) = _
    rw [← h]
    rfl
  · apply ProbabilityMeasure.toMeasure_injective
    exact (congrArg (Measure.map ((instantMixing I X μ).toCompletion s))
      (instantMixing_kernel_of_ne hst hne y)).symm

variable (I X)

/-- Instant mixing to a point mass is `H`-concentrated for every `H`: at equal times the variance
of two point masses is the squared distance, and between distinct times both rows are the same
point mass. -/
theorem isHConcentrated_instantMixing_dirac (a : X) (H : ℝ≥0) :
    (instantMixing I X (Measure.dirac a)).IsHConcentrated H := by
  change ∀ (s t : I) (_ : s ≤ t) (x y : X),
    metricVariance (MetricFlow.mixingKernel I X (Measure.dirac a) s t x)
      (MetricFlow.mixingKernel I X (Measure.dirac a) s t y) ≤
    edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ)))
  intro s t _ x y
  rcases eq_or_ne s t with rfl | h
  · rw [MetricFlow.mixingKernel, ite_eq_left rfl, Kernel.id_apply, Kernel.id_apply,
      metricVariance_dirac_dirac]
    exact le_self_add
  · rw [MetricFlow.mixingKernel, ite_eq_right h, Kernel.const_apply, Kernel.const_apply,
      metricVariance_dirac_dirac, edist_self]
    simp

end InstantMixing

/-- Non-vacuity with nontrivial kernels. Over the two times `0 < 1`, instant mixing to the
midpoint of the open interval `(0, 1)` is a `0`-concentrated pre-metric flow whose two slices are
nontrivial and incomplete, and whose backward kernel sends every point to the same point mass
`δ_a`. Its completion has the row `δ_a` at every point of the completed later slice, including
the two endpoints added by completion. -/
theorem exists_isHConcentrated_two_time_not_completeSpace :
    ∃ (Y : PreMetricFlow.{0} ({0, 1} : Set ℝ)) (a : Y.Slice ⟨0, by simp⟩),
      (∀ t, Nontrivial (Y.Slice t) ∧ ¬ CompleteSpace (Y.Slice t)) ∧ Y.IsHConcentrated 0 ∧
      (∀ y, Y.kernel ⟨0, by simp⟩ ⟨1, by simp⟩ (Subtype.mk_le_mk.mpr zero_le_one) y =
        Measure.dirac a) ∧
      ∀ x, Y.completion.kernel ⟨0, by simp⟩ ⟨1, by simp⟩ (Subtype.mk_le_mk.mpr zero_le_one) x =
        Measure.dirac (Y.toCompletion _ a) := by
  let a : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hne : (⟨0, by simp⟩ : ({0, 1} : Set ℝ)) ≠ ⟨1, by simp⟩ := fun h =>
    zero_ne_one (congrArg Subtype.val h)
  have hnt : Nontrivial (Ioo (0 : ℝ) 1) :=
    ⟨⟨a, ⟨1 / 4, by norm_num, by norm_num⟩, fun h => by
      have := congrArg Subtype.val h
      norm_num [a] at this⟩⟩
  have hnc : ¬ CompleteSpace (Ioo (0 : ℝ) 1) := fun h => by
    have hc : IsComplete (Ioo (0 : ℝ) 1) := completeSpace_coe_iff_isComplete.mp h
    have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    rw [hc.isClosed.closure_eq] at h1
    exact lt_irrefl _ h1.2
  refine ⟨instantMixing _ (Ioo (0 : ℝ) 1) (Measure.dirac a), a, fun _ => ⟨hnt, hnc⟩,
    isHConcentrated_instantMixing_dirac _ _ a 0, fun y => instantMixing_kernel_of_ne _ hne y,
    fun x => ?_⟩
  have hm := (instantMixing ({0, 1} : Set ℝ) (Ioo (0 : ℝ) 1)
    (Measure.dirac a)).measurable_toCompletion
  exact (completion_kernel_instantMixing _ hne x).trans (Measure.map_dirac' (hm _) a)

end Bamler.PreMetricFlow
