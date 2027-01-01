/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Evaluation time of a regular-chart pullback -/
noncomputable section
open Set Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
namespace RicciFlow.VolumeDichotomy

/-- A time-dependent observable can be frozen at the chart evaluation time.
Outside the chart interval both pullbacks take their common default value. -/
theorem closedChart_pullFun_freeze_time {I : Set ℝ} {F : MetricFlow I} (φ : F.RegularChart)
    {M : Type*} (e : M → φ.Carrier) (v : ℝ → F.SpaceTime → ℝ) (t : ℝ) (x : M) :
    pullFun φ e (fun z => v t z) (t,x) = pullFun φ e (fun z => v z.time z) (t,x) := by
  classical
  by_cases ht : t ∈ φ.times
  · simp only [SmoothConvergence.pullFun, dite_eq_left ht, RegularChart.toSpaceTime_time]
  · simp only [SmoothConvergence.pullFun, dite_eq_right ht]

end RicciFlow.VolumeDichotomy
