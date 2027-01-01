/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAmbientRadiusLimsup
import RicciFlow.VolumeDichotomy.ClosedRowRadiusPowerCount
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction

/-! # Singular covers from the two closed-flow radius theorems

The uniform closed-flow estimates count low-radius source points. Positive
limsup gives the actual source dimension in the original ambient limit. Together
these facts supply the terminal-pole covering theorem on the selected limit.
-/

noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N]

/-- On a specified closed presentation, positive limsup of the actual curvature
radius implies full local dimension at the limiting strict-past point. -/
theorem ClosedNoncollapsedLimitPresentation.regularOfPositiveRowRadius_of_original_comparison
    [CompactSpace N] [NeZero (Module.finrank ℝ E)] {h b : ℝ} {hh : 0 ≤ h}
    {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q)
    (full : Q.times = Iic h) (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hpole : Q.HasSingletonSlice h) : P.RegularOfPositiveRowRadius full := by
  intro w y atLimit conv _ positive
  have ht : ((y none).time : ℝ) < h := by rw [atLimit]; exact w.time.2
  have dim := P.original_localDimension_of_original_radius_limsup_pos
    full hH hpole y conv ht positive
  rw [atLimit] at dim
  let incl : Iio h ⊆ Q.times := by rw [full]; exact Iio_subset_Iic_self
  have left (t : Iio h) : IsLeftAccumulationTime (Iio h) t := by
    apply isLeftAccumulationTime_of_ordConnected ordConnected_Iio t
    refine ⟨⟨(t : ℝ) - 1, ?_⟩, ?_⟩
    · change (t : ℝ) - 1 < h
      exact (sub_lt_self (t : ℝ) one_pos).trans (mem_Iio.mp t.property)
    · change (t : ℝ) - 1 < (t : ℝ)
      exact sub_lt_self _ one_pos
  exact (hasLocalDimension_restrict_iff (F := Q.flow) incl ordConnected_Iio
    (isOpen_Iio.preimage continuous_subtype_val) left w (Module.finrank ℝ E)).mpr dim

/-- Propositions 16.1 and 17.1 on the original closed flows imply the counted
terminal-window cover. All required charts at positive-radius limits are derived
from the prescribed source data. -/
theorem closedTerminalPoleSingularCoverStatement_of_closed_flow_radius_theorems
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ClosedTerminalPoleSingularCoverStatement E N := by
  apply closedTerminalPoleSingularCoverStatement_of_row_radius
  intro _ _ hdim h hh L Q full _ hpole hH P
  exact ⟨P.regularOfPositiveRowRadius_of_original_comparison full (by rwa [hdim]) hpole,
    P.rowLowRadiusPowerCovers_of_closed_regularity hdim h17 hthree⟩

end RicciFlow.VolumeDichotomy
