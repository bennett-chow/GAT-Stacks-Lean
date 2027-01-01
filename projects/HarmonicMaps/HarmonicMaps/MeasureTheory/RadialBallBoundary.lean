/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sphere nullity from radial ball laws

Continuity of open-ball masses from above rules out
sphere mass. A local power law gives this only at strictly interior positive
radii; it does not remove a possible atom on the outer source sphere.
-/

open Filter Set Metric
open scoped Topology
namespace MeasureTheory
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]

/-- Right continuity of the open-ball mass excludes mass on its sphere. -/
theorem measure_sphere_eq_zero_of_continuousWithinAt_measureReal_ball
    (a : E) (r : ℝ)
    (hc : ContinuousWithinAt (fun t => μ.real (ball a t)) (Ioi r) r) :
    μ (sphere a r) = 0 := by
  have hle : μ.real (closedBall a r) ≤ μ.real (ball a r) := by
    apply ge_of_tendsto hc
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact measureReal_mono (closedBall_subset_ball ht)
  have he : μ.real (closedBall a r) = μ.real (ball a r) :=
    le_antisymm hle (measureReal_mono ball_subset_closedBall)
  apply (measureReal_eq_zero_iff).mp
  rw [← closedBall_sdiff_ball, measureReal_sdiff ball_subset_closedBall measurableSet_ball,
    he, sub_self]

/-- A local power law for open-ball masses excludes all strictly interior
positive-radius spheres. The outer sphere is deliberately not included. -/
theorem measure_sphere_eq_zero_of_measureReal_ball_rpow
    (a : E) {R α r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hlaw : ∀ s, 0 < s → s ≤ R →
      μ.real (ball a s) = (s / R) ^ α * μ.real (ball a R)) :
    μ (sphere a r) = 0 := by
  have hR : 0 < R := hr.trans hrR
  have hc : ContinuousAt (fun s : ℝ => (s / R) ^ α * μ.real (ball a R)) r :=
    ((continuousAt_id.div_const R).rpow_const
      (Or.inl (div_pos hr hR).ne')).mul_const _
  apply measure_sphere_eq_zero_of_continuousWithinAt_measureReal_ball
  apply ContinuousAt.continuousWithinAt
  apply hc.congr
  filter_upwards [eventually_gt_nhds hr, eventually_lt_nhds hrR] with s hs hsR
  exact (hlaw s hs hsR.le).symm

end MeasureTheory
