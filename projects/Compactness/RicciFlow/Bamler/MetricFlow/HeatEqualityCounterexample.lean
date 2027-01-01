/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatEquality
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The printed support form of the heat-flow equality criterion fails at an initial time

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023,
Proposition 3.11(b,c) (p. 1145) assert: if `u_s ≤ a` (resp. `u_s ≥ a`) and `s < t`, then
`u_t(x) = a` if and only if `u_s ≡ a` on `supp ν_{x;s}`.

The almost-everywhere form is `HeatFlow.value_eq_iff_ae_of_le`. The pointwise form needs
regularity of `u_s`. That regularity is available when the same bound holds at a strictly
earlier time (`HeatFlow.value_eq_iff_forall_support_of_le_past`), but not at an initial time,
where heat-flow data are arbitrary measurable functions.

This file builds an actual metric flow with non-Dirac rows: every strictly backward
transition row is the standard Gaussian on `ℝ`. Changing the constant initial datum `1` on
the null set `{0}` gives a heat flow with `u_0 ≤ 1` and `u_t ≡ 1` for `t > 0`, while
`u_0(0) = 0` and `0` lies in the support of every row. This refutes the unrestricted
printed forms of both 3.11(b) and 3.11(c).

The flow `constantMixingFlow` generalizes the instantaneous-collapse flow of
`CollapseExample.lean` from a point mass to an arbitrary probability measure. Its Gaussian
regularization law holds through the constant alternative.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal

universe u

namespace Bamler.MetricFlow

/-- Identity at equal times and the constant kernel with a fixed measure at distinct times. -/
noncomputable def constantMixingKernel (I : Set ℝ) (X : Type u) [MeasurableSpace X]
    (μ : Measure X) (s t : I) : Kernel X X :=
  if s = t then Kernel.id else Kernel.const X μ

/-- Every row of the constant mixing kernel is a probability measure. -/
instance constantMixingKernel_isMarkov {_I : Set ℝ} (X : Type u) [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s t : _I) :
    IsMarkovKernel (constantMixingKernel _I X μ s t) := by
  unfold constantMixingKernel
  split <;> infer_instance

/-- A complete separable slice in which every strictly backward transition row is one fixed
probability measure. With a point mass this is `instantCollapse`. -/
noncomputable abbrev constantMixingFlow (I : Set ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : MetricFlow I where
  Slice _ := X
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s t _ := constantMixingKernel I X μ s t
  markov _ _ _ := inferInstance
  kernel_refl t := by simp [constantMixingKernel]
  kernel_comp r s t hrs hst := by
    by_cases hrs' : r = s
    · subst s
      simp [constantMixingKernel]
    · by_cases hst' : s = t
      · subst t
        simp [constantMixingKernel]
      · have hrt : r ≠ t := by
          intro heq
          subst t
          exact hrs' (le_antisymm hrs hst)
        simp [constantMixingKernel, hrs', hst', hrt]
  gaussian_regularization s t hst T f hf hb hi := by
    left
    refine ⟨∫ y, f y ∂μ, fun x => ?_⟩
    simp [constantMixingKernel, ne_of_lt hst]

/-- Strictly backward rows of the constant mixing flow are the fixed measure. -/
theorem constantMixingFlow_kernel_of_lt (I : Set ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (s t : I) (hst : s < t) (x : X) :
    (constantMixingFlow I X μ).kernel s t hst.le x = μ := by
  simp [constantMixingKernel, ne_of_lt hst]

namespace GaussianMixing

/-- The metric flow on nonnegative times whose strictly backward rows are all the standard
Gaussian on `ℝ`. -/
noncomputable abbrev gaussianMixingFlow : MetricFlow.{0} (Ici (0 : ℝ)) :=
  constantMixingFlow (Ici (0 : ℝ)) ℝ (gaussianReal 0 1)

/-- The origin is in the support of the standard Gaussian. -/
theorem zero_mem_support_gaussianReal : (0 : ℝ) ∈ (gaussianReal 0 1).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  rw [pos_iff_ne_zero]
  intro h0
  have hvol : volume U = 0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  exact (ne_of_gt (Measure.measure_pos_of_mem_nhds volume hU)) hvol

/-- The standard Gaussian gives the origin measure zero. -/
theorem gaussianReal_singleton_zero : gaussianReal 0 1 {(0 : ℝ)} = 0 :=
  gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)

/-- Strictly backward rows of `gaussianMixingFlow` are the standard Gaussian, hence not point
masses. -/
theorem gaussianMixingFlow_kernel_of_lt (s t : Ici (0 : ℝ)) (hst : s < t) (x : ℝ) :
    gaussianMixingFlow.kernel s t hst.le x = gaussianReal 0 1 :=
  constantMixingFlow_kernel_of_lt _ _ _ s t hst x

/-- The strictly backward rows of `gaussianMixingFlow` are not point masses. -/
theorem gaussianMixingFlow_kernel_ne_dirac (s t : Ici (0 : ℝ)) (hst : s < t) (x y : ℝ) :
    gaussianMixingFlow.kernel s t hst.le x ≠ Measure.dirac y := by
  rw [gaussianMixingFlow_kernel_of_lt s t hst x]
  intro h
  have h1 := congrArg (fun m : Measure ℝ => m {y}) h
  simp only [Measure.dirac_apply_of_mem (mem_singleton y)] at h1
  have h0 : gaussianReal 0 1 {y} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
  rw [h0] at h1
  exact zero_ne_one h1

/-- The constant datum `1` modified on the null set `{0}`. -/
noncomputable def punctureData : ℝ → ℝ := ({0}ᶜ : Set ℝ).indicator 1

/-- The modified datum is measurable. -/
theorem measurable_punctureData : Measurable punctureData :=
  measurable_one.indicator (measurableSet_singleton 0).compl

/-- The modified datum is bounded above by one. -/
theorem punctureData_le_one (y : ℝ) : punctureData y ≤ 1 := by
  unfold punctureData
  by_cases hy : y ∈ ({0}ᶜ : Set ℝ) <;> simp [hy]

/-- The modified datum is bounded in norm by one. -/
theorem norm_punctureData_le (y : ℝ) : ‖punctureData y‖ ≤ 1 := by
  unfold punctureData
  by_cases hy : y ∈ ({0}ᶜ : Set ℝ) <;> simp [hy]

/-- The modified datum equals `1` almost everywhere for the standard Gaussian. -/
theorem punctureData_ae_eq_one : ∀ᵐ y ∂gaussianReal 0 1, punctureData y = 1 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp gaussianReal_singleton_zero] with y hy
  simp [punctureData, hy]

/-- The time origin, the least time of `gaussianMixingFlow`. -/
def timeZero : Ici (0 : ℝ) := ⟨0, mem_Ici.mpr le_rfl⟩

/-- The time one. -/
def timeOne : Ici (0 : ℝ) := ⟨1, mem_Ici.mpr zero_le_one⟩

/-- Time zero precedes time one. -/
theorem timeZero_lt_timeOne : timeZero < timeOne :=
  Subtype.coe_lt_coe.mp (show (0 : ℝ) < 1 by norm_num)

/-- The time origin is the least time. -/
theorem timeZero_le (t : Ici (0 : ℝ)) : timeZero ≤ t :=
  Subtype.coe_le_coe.mp t.property

/-- The heat flow of `gaussianMixingFlow` with initial datum `punctureData`. -/
noncomputable def punctureHeat : gaussianMixingFlow.HeatFlow :=
  heatFlowOfInitial gaussianMixingFlow timeZero timeZero_le punctureData
    measurable_punctureData 1 norm_punctureData_le

/-- The punctured heat flow has the modified initial datum. -/
theorem punctureHeat_initial : punctureHeat.value timeZero = punctureData :=
  heatFlowOfInitial_initial _ _ _ _ _ _ _

/-- At every strictly later time the punctured heat flow is identically one. -/
theorem punctureHeat_value_of_pos (t : Ici (0 : ℝ)) (ht : timeZero < t) (x : ℝ) :
    punctureHeat.value t x = 1 := by
  change (∫ y, punctureData y ∂gaussianMixingFlow.kernel timeZero t _ x) = 1
  rw [gaussianMixingFlow_kernel_of_lt timeZero t ht x, integral_congr_ae punctureData_ae_eq_one]
  simp

/-- The punctured heat flow is bounded above by one at the initial time. -/
theorem punctureHeat_initial_le_one (y : ℝ) : punctureHeat.value timeZero y ≤ 1 := by
  rw [punctureHeat_initial]
  exact punctureData_le_one y

/-- The punctured heat flow is zero at the origin at the initial time. -/
theorem punctureHeat_initial_zero : punctureHeat.value timeZero 0 = 0 := by
  rw [punctureHeat_initial]
  simp [punctureData]

/-- The almost-everywhere criterion is realized nonvacuously by a non-Dirac row: at time one
the punctured flow attains its bound, and the initial datum equals the bound almost
everywhere but not on the whole support. -/
theorem punctureHeat_ae_but_not_support :
    punctureHeat.value timeOne 0 = 1 ∧
      (∀ᵐ y ∂gaussianMixingFlow.kernel timeZero timeOne timeZero_lt_timeOne.le 0,
        punctureHeat.value timeZero y = 1) ∧
      (0 : ℝ) ∈ (gaussianMixingFlow.kernel timeZero timeOne timeZero_lt_timeOne.le 0).support ∧
      punctureHeat.value timeZero 0 ≠ 1 := by
  refine ⟨punctureHeat_value_of_pos timeOne timeZero_lt_timeOne 0, ?_, ?_, ?_⟩
  · exact (punctureHeat.value_eq_iff_ae_of_le gaussianMixingFlow timeZero timeOne
      timeZero_lt_timeOne.le punctureHeat_initial_le_one 0).mp
      (punctureHeat_value_of_pos timeOne timeZero_lt_timeOne 0)
  · rw [gaussianMixingFlow_kernel_of_lt timeZero timeOne timeZero_lt_timeOne 0]
    exact zero_mem_support_gaussianReal
  · rw [punctureHeat_initial_zero]
    norm_num

end GaussianMixing

open GaussianMixing

/-- The unrestricted printed form of journal Proposition 3.11(b) is false: equality at a later
point need not force equality of the earlier slice on the support of the row. -/
theorem not_forall_value_eq_iff_forall_support_of_le :
    ¬ ∀ (F : MetricFlow.{0} (Ici (0 : ℝ))) (u : F.HeatFlow) (s t : Ici (0 : ℝ))
      (hst : s < t) (a : ℝ), (∀ y, u.value s y ≤ a) → ∀ x : F.Slice t,
        (u.value t x = a ↔ ∀ y ∈ (F.kernel s t hst.le x).support, u.value s y = a) := by
  intro h
  obtain ⟨h1, -, h0, hne⟩ := punctureHeat_ae_but_not_support
  have := (h gaussianMixingFlow punctureHeat timeZero timeOne timeZero_lt_timeOne 1
    punctureHeat_initial_le_one 0).mp h1 0 h0
  exact hne this

/-- The unrestricted printed form of journal Proposition 3.11(c) is false, by the negative of
the punctured heat flow. -/
theorem not_forall_value_eq_iff_forall_support_of_ge :
    ¬ ∀ (F : MetricFlow.{0} (Ici (0 : ℝ))) (u : F.HeatFlow) (s t : Ici (0 : ℝ))
      (hst : s < t) (a : ℝ), (∀ y, a ≤ u.value s y) → ∀ x : F.Slice t,
        (u.value t x = a ↔ ∀ y ∈ (F.kernel s t hst.le x).support, u.value s y = a) := by
  intro h
  obtain ⟨h1, -, h0, hne⟩ := punctureHeat_ae_but_not_support
  have hge : ∀ y, (-1 : ℝ) ≤ (punctureHeat.neg gaussianMixingFlow).value timeZero y := by
    intro y
    simpa using punctureHeat_initial_le_one y
  have := (h gaussianMixingFlow (punctureHeat.neg gaussianMixingFlow) timeZero timeOne
    timeZero_lt_timeOne (-1) hge 0).mp (by simp [h1]) 0 h0
  simp only [HeatFlow.neg_value, neg_inj] at this
  exact hne this

end Bamler.MetricFlow
