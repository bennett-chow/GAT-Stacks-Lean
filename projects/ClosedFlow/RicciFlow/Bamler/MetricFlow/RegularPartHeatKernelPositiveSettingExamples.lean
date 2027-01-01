/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositiveSetting
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationExamples

/-!
# Non-vacuity: the pair and `Setting` forms of the positivity of the heat kernel

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12(f)
(lane F-912f; R-AIR25 of IC-129, advisory A1, after the reviewer's consumer). The pair form
`Bamler.MetricFlowPair.regularPartHeatKernel_pos` and the `Setting` form
`SmoothConvergence.Setting.regularPartHeatKernel_pos` applied to the one-point pair over `ℝ`
(dimension `0`, `pointPair`, `pointPair_setting`), every point of which is regular.

Labels: P (instances, every hypothesis discharged). No K.
-/

open Set
open Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.HeatKernelPositiveExamples

/-- Every point of the one-point pair's flow is regular (the identity chart `onePointChart`). -/
theorem point_regular (y : pointPair.flow.SpaceTime) : y ∈ pointPair.flow.regularPart := by
  obtain ⟨⟨t, ht⟩, p⟩ := y
  exact onePointChart.isRegularPoint ((0 : EuclideanSpace ℝ (Fin 0)), ⟨t, trivial⟩)
    (show (univ : Set ℝ) ∈ _ from Filter.univ_mem)

/-- **The pair form on the one-point pair**: `K(x;y) > 0` whenever `𝔱(y) < 𝔱(x)`. -/
theorem point_pos_pair (x y : pointPair.flow.SpaceTime) (hyx : (y.time : ℝ) < x.time) :
    0 < pointPair.flow.regularPartHeatKernel x y :=
  pointPair.regularPartHeatKernel_pos ordConnected_univ
    (fun t _ => ⟨t - 1, trivial, by linarith⟩) (point_regular y) hyx

/-- **The `Setting` form on the one-point pair** (`pointPair_setting`). -/
theorem point_pos_setting (x y : pointPair.flow.SpaceTime) (hyx : (y.time : ℝ) < x.time) :
    0 < pointPair.flow.regularPartHeatKernel x y :=
  Setting.regularPartHeatKernel_pos pointPair_setting none (point_regular y) hyx

end Bamler.MetricFlow.SmoothConvergence.HeatKernelPositiveExamples

end
