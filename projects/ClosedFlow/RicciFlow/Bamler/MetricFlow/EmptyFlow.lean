/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuity
import RicciFlow.Bamler.MetricFlow.Support
import RicciFlow.Bamler.MetricFlow.Concentration
/-! # The all-empty metric flow
Empty slices are permitted by the metric-flow axioms. This model records their
consequences without imposing a probability or nonemptiness assumption.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace Bamler.MetricFlow
/-- The metric flow with an empty slice at every time. -/
def emptyMetricFlow (I : Set ℝ) : MetricFlow I where
  Slice _ := ↥(∅ : Set ℝ)
  metric _ := inferInstance
  complete _ := isClosed_empty.completeSpace_coe
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel _ _ _ := Kernel.id
  markov _ _ _ := inferInstance
  kernel_refl _ := rfl
  kernel_comp _ _ _ _ _ := by simp
  gaussian_regularization _ _ _ _ _ _ _ _ := Or.inl ⟨0, fun x => x.2.elim⟩
/-- Concentration holds with any nonnegative constant. -/
theorem emptyMetricFlow_concentrated (I : Set ℝ) (H : ℝ≥0) :
    (emptyMetricFlow I).IsHConcentrated H := fun _ _ _ x => x.2.elim
/-- The all-empty flow is universally time continuous. -/
theorem emptyMetricFlow_timeContinuous (I : Set ℝ) :
    (emptyMetricFlow I).IsTimeContinuous :=
  isTimeContinuous_of_subsingleton _ (fun _ => ⟨fun x _ => x.2.elim⟩)
/-- Every empty slice has full intrinsic support. -/
theorem emptyMetricFlow_support (I : Set ℝ) (t : I) :
    (emptyMetricFlow I).sliceSupport t = univ := by
  ext x
  exact x.2.elim

end Bamler.MetricFlow
