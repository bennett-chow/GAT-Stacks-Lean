/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.InductiveLimitMeasure
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Isometric transport preserves local finiteness, full support and exact ball restrictions. -/

noncomputable section
open Set Metric Filter MeasureTheory
namespace MeasureTheory.Measure
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Proper isometric transport preserves local finiteness. -/
theorem isLocallyFinite_map_isometryEquiv [ProperSpace X]
    (e : X ≃ᵢ Y) (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (μ.map e) := by
  refine ⟨fun y => ⟨closedBall y 1, closedBall_mem_nhds y zero_lt_one, ?_⟩⟩
  rw [Measure.map_apply e.continuous.measurable measurableSet_closedBall, e.preimage_closedBall]
  exact (isCompact_closedBall (e.symm y) 1).measure_lt_top

/-- Full support is preserved by an isometric equivalence. -/
theorem support_map_isometryEquiv_eq_univ (e : X ≃ᵢ Y) (μ : Measure X)
    (hμ : μ.support = univ) : (μ.map e).support = univ := by
  apply eq_univ_of_forall
  intro y
  apply (nhds_basis_opens y).mem_measureSupport.mpr
  intro U hU
  rw [Measure.map_apply e.continuous.measurable hU.2.measurableSet]
  apply (Measure.mem_support_iff_forall (e.symm y)).mp (by rw [hμ]; trivial)
  apply e.continuous.continuousAt.preimage_mem_nhds
  simpa only [e.apply_symm_apply] using hU.2.mem_nhds hU.1
end MeasureTheory.Measure

namespace MeasureTheory.FiniteMeasure
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Ball restriction commutes with isometric transport. -/
theorem map_restrict_ball_isometryEquiv (e : X ≃ᵢ Y) (μ : FiniteMeasure X)
    (x : X) (r : ℝ) :
    (μ.restrict (ball x r)).map e = (μ.map e).restrict (ball (e x) r) := by
  apply FiniteMeasure.toMeasure_injective
  change ((μ : Measure X).restrict (ball x r)).map e =
    ((μ : Measure X).map e).restrict (ball (e x) r)
  rw [Measure.restrict_map e.continuous.measurable measurableSet_ball,
    e.isometry.preimage_ball]
end MeasureTheory.FiniteMeasure
