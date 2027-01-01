/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatEqualityCounterexample
import RicciFlow.Bamler.MetricFlow.HeatGaussianProfile
import RicciFlow.Bamler.MetricFlow.HeatIntegrabilityCounterexample

/-!
# Consumers and edge cases for the heat-flow analysis of journal Propositions 3.11, 3.12, 3.15

Checked uses of the new theorems on actual metric flows:

* non-Dirac rows, and the strict-inequality criterion on them;
* a null-set modification separating almost-everywhere equality from equality on the support,
  next to the equal-time and later-time forms where the pointwise statement does hold;
* the strong maximum principle;
* zero and constant scaling in the Gaussian-profile statement, including both extreme
  constants;
* a nonnegative unbounded heat flow whose earlier integrability follows from the backward
  theorem.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Bamler.MetricFlow

open GaussianMixing

/-! ### Non-Dirac rows and the strict criterion -/

/-- The rows of `gaussianMixingFlow` are not point masses. -/
example (x : ℝ) :
    gaussianMixingFlow.kernel timeZero timeOne timeZero_lt_timeOne.le x ≠ Measure.dirac x :=
  gaussianMixingFlow_kernel_ne_dirac _ _ timeZero_lt_timeOne x x

/-- Half-line data on a non-Dirac row: the strict criterion shows the bound `1` is not
attained, since the data are below `1` on the negative half-line, a set of positive Gaussian
measure. -/
example (x : ℝ) :
    (heatFlowOfInitial gaussianMixingFlow timeZero timeZero_le ((Ioi (0 : ℝ)).indicator 1)
      (measurable_one.indicator measurableSet_Ioi) 1 (fun y => by
        by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hy])).value timeOne x < 1 := by
  set u := heatFlowOfInitial gaussianMixingFlow timeZero timeZero_le
    ((Ioi (0 : ℝ)).indicator 1) (measurable_one.indicator measurableSet_Ioi) 1 (fun y => by
      by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hy])
  have hinit := heatFlowOfInitial_initial gaussianMixingFlow timeZero timeZero_le
    ((Ioi (0 : ℝ)).indicator 1) (measurable_one.indicator measurableSet_Ioi) 1 (fun y => by
      by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hy])
  have hle : ∀ y, u.value timeZero y ≤ 1 := by
    intro y
    rw [hinit]
    by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [hy]
  rw [u.value_lt_iff_frequently_of_le gaussianMixingFlow timeZero timeOne
    timeZero_lt_timeOne.le hle x, gaussianMixingFlow_kernel_of_lt timeZero timeOne
    timeZero_lt_timeOne x, frequently_ae_iff]
  intro h0
  have hsub : Iio (0 : ℝ) ⊆ {y | u.value timeZero y < 1} := by
    intro y hy
    rw [mem_ofPred_eq, hinit]
    have : y ∉ Ioi (0 : ℝ) := fun h => lt_asymm hy (mem_Ioi.mp h)
    simp [this]
  have hvol : volume (Iio (0 : ℝ)) = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero (measure_mono_null hsub h0)
  simp at hvol

/-! ### Almost-everywhere versus support equality -/

/-- A null-set modification: equality holds at time one and almost everywhere at time zero,
but fails at a point of the support. -/
example : punctureHeat.value timeOne 0 = 1 ∧
    ¬ ∀ y ∈ (gaussianMixingFlow.kernel timeZero timeOne timeZero_lt_timeOne.le 0).support,
      punctureHeat.value timeZero y = 1 := by
  obtain ⟨h1, -, h0, hne⟩ := punctureHeat_ae_but_not_support
  exact ⟨h1, fun h => hne (h 0 h0)⟩

/-- At equal times the pointwise form holds with no hypothesis, even for the modified data. -/
example : ¬ ∀ y ∈ (gaussianMixingFlow.kernel timeZero timeZero le_rfl 0).support,
    punctureHeat.value timeZero y = 1 := by
  rw [← punctureHeat.value_eq_iff_forall_support_self gaussianMixingFlow timeZero 1 0,
    punctureHeat_initial_zero]
  norm_num

/-- At the later time one the bound already holds at time zero, so the pointwise form holds at
time one for every later row. -/
example (t : Ici (0 : ℝ)) (hst : timeOne ≤ t) (x : ℝ) :
    ∀ y ∈ (gaussianMixingFlow.kernel timeOne t hst x).support,
      punctureHeat.value timeOne y = 1 := by
  rw [← punctureHeat.value_eq_iff_forall_support_of_le_past gaussianMixingFlow timeZero
    timeOne t timeZero_lt_timeOne hst punctureHeat_initial_le_one x]
  exact punctureHeat_value_of_pos t (lt_of_lt_of_le timeZero_lt_timeOne hst) x

/-- The strong maximum principle: equality at one later point gives equality everywhere. -/
example (z : ℝ) : punctureHeat.value timeOne z = 1 :=
  punctureHeat.forall_value_eq_of_value_eq_of_le gaussianMixingFlow timeZero timeOne
    timeZero_lt_timeOne punctureHeat_initial_le_one
    (punctureHeat_value_of_pos timeOne timeZero_lt_timeOne 0) z

/-! ### Zero and constant scaling in the Gaussian-profile statement -/

/-- Zero scaling with a positive parameter: the zero flow is `0 · Φ ∘ g`. -/
example {I : Set ℝ} (F : MetricFlow I) (s t : I) (hst : s < t) {T : ℝ≥0} (hT : 0 < T) :
    ∃ g : F.Slice t → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((t : ℝ) - (s : ℝ)) + T))⁻¹ g ∧
        ∀ x, (HeatFlow.const F 0).value t x = 0 * gaussianProfile (g x) :=
  (HeatFlow.const F 0).exists_gaussianProfile_of_pos F s t hst hT 0
    (f := fun _ => 0) ((LipschitzWith.const _).weaken zero_le) (fun y => by simp)

/-- A constant strictly between the extremes falls in the profile alternative at zero
parameter, with a constant profile preimage. -/
example {I : Set ℝ} (F : MetricFlow I) (t : I) :
    ∃ g : F.Slice t → ℝ, ∀ x, (HeatFlow.const F (1 / 2)).value t x = 1 * gaussianProfile (g x) :=
  ⟨fun _ => gaussianQuantile ⟨1 / 2, by norm_num, by norm_num⟩, fun x => by
    rw [HeatFlow.const_value, gaussianProfile_gaussianQuantile, one_mul]⟩

/-- Both extreme constants need the constant alternative. -/
example (t : Icc (0 : ℝ) 1) :
    (¬ ∃ g : (onePoint (Icc (0 : ℝ) 1)).Slice t → ℝ,
        ∀ x, (HeatFlow.const (onePoint (Icc (0 : ℝ) 1)) 0).value t x =
          2 * gaussianProfile (g x)) ∧
      ¬ ∃ g : (onePoint (Icc (0 : ℝ) 1)).Slice t → ℝ,
        ∀ x, (HeatFlow.const (onePoint (Icc (0 : ℝ) 1)) 2).value t x =
          2 * gaussianProfile (g x) := by
  have : Nonempty ((onePoint (Icc (0 : ℝ) 1)).Slice t) := ⟨PUnit.unit⟩
  exact ⟨HeatFlow.not_exists_gaussianProfile_const _ t two_ne_zero (Or.inl rfl),
    HeatFlow.not_exists_gaussianProfile_const _ t two_ne_zero (Or.inr rfl)⟩

/-- The zero-parameter trichotomy applied to the punctured flow on Gaussian rows. -/
example : (∀ x, punctureHeat.value timeOne x = 0) ∨ (∀ x, punctureHeat.value timeOne x = 1) ∨
    ∃ g : ℝ → ℝ,
      LipschitzWith (NNReal.sqrt (Real.toNNReal ((timeOne : ℝ) - (timeZero : ℝ))))⁻¹ g ∧
        ∀ x, punctureHeat.value timeOne x = 1 * gaussianProfile (g x) :=
  punctureHeat.gaussianProfile_trichotomy gaussianMixingFlow timeZero timeOne
    timeZero_lt_timeOne fun y => ⟨by
      rw [punctureHeat_initial]
      unfold punctureData
      by_cases hy : y ∈ ({0}ᶜ : Set ℝ) <;> simp [hy], punctureHeat_initial_le_one y⟩

/-! ### A nonnegative unbounded integrability consumer -/

open SignedBackward in
/-- The nonnegative heat flow `absHeat` has unbounded time-zero data. For the conjugate heat
flow ending at a point mass, its time-one slice is integrable, and the backward theorem gives
time-zero integrability. -/
example : (∀ C : ℝ, ∃ y, C < absHeat.value time0 y) ∧
    Integrable (absHeat.value time0)
      ((conjugateHeatFlowOfTerminal signedFlow time1 le_time1
        ⟨Measure.dirac (far 0), inferInstance⟩).probability time0 : Measure carrier) := by
  refine ⟨absHeat_zero_unbounded, ?_⟩
  apply absHeat.integrable_backward_of_ge signedFlow _ time0 time1 time0_lt_time1.le
    (absHeat_nonneg time0)
  rw [show ((conjugateHeatFlowOfTerminal signedFlow time1 le_time1
      ⟨Measure.dirac (far 0), inferInstance⟩).probability time1 : Measure carrier) =
      Measure.dirac (far 0) from
    congrArg Subtype.val (conjugateHeatFlowOfTerminal_terminal signedFlow time1 le_time1 _)]
  exact integrable_dirac enorm_lt_top

end Bamler.MetricFlow
