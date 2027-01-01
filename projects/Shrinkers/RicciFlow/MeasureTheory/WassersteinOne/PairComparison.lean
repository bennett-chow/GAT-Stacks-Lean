/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMetric

/-! # Comparing two original transport costs through their embedded rows

The two source spaces are complete and separable; the common ambient is an
arbitrary Borel metric space. No moment or ambient compactness is assumed.
-/

set_option autoImplicit false
open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure

/-- The change in original primal transport cost is controlled by the two actual
row costs in any common isometric realization. All costs may be infinite. -/
theorem wassersteinOnePrimal_le_add_map_costs
    {X Y Z : Type*} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MetricSpace Y] [CompleteSpace Y] [SeparableSpace Y] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ ν : ProbabilityMeasure X) (μ' ν' : ProbabilityMeasure Y)
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) :
    wassersteinOnePrimal μ ν ≤ wassersteinOnePrimal μ' ν' +
      (wassersteinOnePrimal (μ.map i) (μ'.map j) +
        wassersteinOnePrimal (ν.map i) (ν'.map j)) := by
  calc
    _ = wassersteinOnePrimal (μ.map i) (ν.map i) :=
      (wassersteinOnePrimal_map_eq_of_complete_source μ ν hi).symm
    _ ≤ wassersteinOnePrimal (μ.map i) (μ'.map j) +
        wassersteinOnePrimal (μ'.map j) (ν.map i) :=
      wassersteinOnePrimal_map_triangle μ μ' ν hi hj hi
    _ ≤ wassersteinOnePrimal (μ.map i) (μ'.map j) +
        (wassersteinOnePrimal (μ'.map j) (ν'.map j) +
          wassersteinOnePrimal (ν'.map j) (ν.map i)) :=
      add_le_add le_rfl (wassersteinOnePrimal_map_triangle μ' ν' ν hj hj hi)
    _ = _ := by
      rw [wassersteinOnePrimal_map_eq_of_complete_source μ' ν' hj,
        wassersteinOnePrimal_map_comm ν' ν hj hi]
      ac_rfl

end MeasureTheory.ProbabilityMeasure
