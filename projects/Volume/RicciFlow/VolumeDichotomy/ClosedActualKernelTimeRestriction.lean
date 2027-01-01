/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.VolumeDichotomy.ClosedLimitHeatDensityRestriction

/-! # The original heat density on an open time restriction

The transition measures agree definitionally on the smaller time domain.
Their densities are selected through different regular charts. Uniqueness
of the continuous density on the actual slice identifies the selections.
-/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology Manifold
universe u
namespace RicciFlow.VolumeDichotomy

/-- The two-point heat kernel is unchanged by an open time restriction.
This includes both its value on the regular chart and its zero extension. -/
theorem closedLimit_regularPartHeatKernel_restrict_time
    {I J : Set ℝ} (F : MetricFlow.{u} I) (hJI : J ⊆ I)
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hJ : J.OrdConnected) (hJl : ∀ t ∈ J, ∃ s ∈ J, s < t)
    (hopen : IsOpen (Subtype.val ⁻¹' J : Set I)) (x y : (F.restrict hJI).SpaceTime) :
    (F.restrict hJI).regularPartHeatKernel x y =
      F.regularPartHeatKernel (F.restrictSpaceTimeEquiv hJI x).val
        (F.restrictSpaceTimeEquiv hJI y).val := by
  let lift (v : (F.restrict hJI).SpaceTime) := (F.restrictSpaceTimeEquiv hJI v).val
  have left (t : J) : IsLeftAccumulationTime J t :=
    isLeftAccumulationTime_of_leftOpen hJ hJl t.2
  by_cases good : y ∈ (F.restrict hJI).regularPart ∧ (y.time : ℝ) < x.time
  · obtain ⟨⟨φ, near, ⟨p, s⟩, rfl⟩, before⟩ := good
    exact regularPartHeatKernel_restrict_chart hI hIl hJI hJ hopen hJl x φ
      ⟨s.2, near⟩ before p
  · have outside : ¬ (lift y ∈ F.regularPart ∧ ((lift y).time : ℝ) < (lift x).time) :=
      fun h => good ⟨(isRegularPoint_restrict_iff hJI hJ hopen left y).mpr h.1, h.2⟩
    exact (regularPartHeatKernel_of_not_mem good).trans
      (regularPartHeatKernel_of_not_mem outside).symm

end RicciFlow.VolumeDichotomy
