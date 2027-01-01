/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalClockFootpointWindow

/-! # Moving a terminal window below all times in a compactness test -/
noncomputable section
open Set MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)
  (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)

/-- Moving the base to an earlier time preserves every member of the original
terminal window, with the same spatial radius and the same terminal pole. -/
theorem closedPastPoleCoverWindow_subset_of_earlier_base {a s : Iio h}
    (has : a ≤ s) (A : ℝ≥0) :
    closedPastPoleCoverWindow Q full p s A ⊆ closedPastPoleCoverWindow Q full p a A := by
  rintro y ⟨hsy,inside⟩
  let time (q : Iio h) : Q.times := ⟨q,full.ge (mem_Iic.mpr q.2.le)⟩
  let terminal : Q.times := ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩
  refine ⟨has.trans hsy,?_⟩
  exact (Q.flow.wassersteinOnePrimal_kernel_mono_of_terminal_times
    (time a) (time s) terminal (time y.time) has s.2.le hsy p y.point).trans_lt inside

end RicciFlow.VolumeDichotomy.Closing
