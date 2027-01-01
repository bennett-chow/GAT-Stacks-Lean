/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.WeakConvergence

/-! # Joint integration against probabilities and continuous tests -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace MeasureTheory.ProbabilityMeasure
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [CompactSpace X]

/-- Actual integration is jointly continuous in a probability with its weak
topology and a continuous real test with its supremum norm topology. -/
theorem continuous_integral_continuousMap_joint :
    Continuous (fun p : ProbabilityMeasure X × C(X, ℝ) =>
      ∫ x, p.2 x ∂(p.1 : Measure X)) := by
  exact FiniteMeasure.continuous_integral.comp
    ((toFiniteMeasure_continuous.comp continuous_fst).prodMk
      ((ContinuousMap.isometryEquivBoundedOfCompact X ℝ).continuous.comp continuous_snd))

end MeasureTheory.ProbabilityMeasure
