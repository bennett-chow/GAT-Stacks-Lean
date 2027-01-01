/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier

/-! Scalar curvature on a finite observed surgery history, including its cut times.
DifferentialGeometry bafefb7ce5ce7e40417641d67e6e95727b7bba1f,
mathlib c55e6e786f49471c72fbddbec5415808896aec1e, Lean 4.35.0-rc3. -/
set_option autoImplicit false

namespace RicciFlow.Book.Surgery

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

-- BEGIN READER nonpositive_scalar_after_cutoff
theorem nonpositive_scalar_after_cutoff {H : ObservedHistory.{u}} {i : Fin H.eventCount}
    {parameters : CutoffParameters} (G : GeometricCutoffRecord H i parameters)
    {b : ℝ} (hb : b ≤ 0)
    (hin : ∀ x : (H.event i).incoming.terminalRegularOpen,
      b ≤ metricScalarAt (H.event i).terminal.metric x) :
    ∀ x : (H.stage i.succ).Carrier, b ≤ metricScalarAt (H.initialMetric i.succ) x := by
  intro x
  rw [← H.event_output i]
  exact G.scalar_preserving b hb hin x
-- END READER nonpositive_scalar_after_cutoff

-- BEGIN READER normalized_scalar_on_observed_history
theorem normalized_scalar_on_observed_history {H : ObservedHistory.{u}}
    {parameters : CutoffParameters} (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    (h0 : ∀ x : (H.stage 0).Carrier, -6 ≤ metricScalarAt (H.initialMetric 0) x) :
    (HistoryScalarLowerBound H (1/4) ∧ TerminalScalarLowerBound H (1/4)) ∧
      ∀ j : Fin (H.eventCount + 1), ∀ x : (H.stage j).Carrier,
        -3 / (2 * (H.time j + 1/4)) ≤ metricScalarAt (H.initialMetric j) x := by
  have hin : ∀ x : (H.stage 0).Carrier,
      -3 / (2 * (H.time 0 + 1/4)) ≤ metricScalarAt (H.initialMetric 0) x := by
    intro x
    rw [H.time_zero]
    norm_num
    exact h0 x
  exact ⟨historyScalarLowerBound_of_history cutoff (by norm_num) hin,
    stageInitial_scalarLowerBound_of_history cutoff (by norm_num) hin⟩
-- END READER normalized_scalar_on_observed_history

#print axioms nonpositive_scalar_after_cutoff
#print axioms normalized_scalar_on_observed_history

end RicciFlow.Book.Surgery
