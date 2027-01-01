/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergence

/-! # Localization of regular-spacetime slice content -/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped ENNReal
universe u
namespace RicciFlow.Geometry.RicciFlowSpacetime

/-- Slice content depends only on the part of the set at the measured time. -/
theorem sliceVolume_eq_sliceOf {I : Set ℝ} {M : Type u} [TopologicalSpace M]
    (𝓢 : RicciFlowSpacetime I M) (t : ℝ) (S : Set M) :
    𝓢.sliceVolume t S = 𝓢.sliceVolume t (𝓢.sliceOf S t) := by
  apply le_antisymm
  · refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
      iSup_le fun U => iSup_le fun hU => iSup_le fun hS => iSup_le fun hd => ?_
    have hSt (j : Fin k) : 𝓢.chartSliceImage (φ j) t (U j) ⊆ 𝓢.sliceOf S t := by
      intro z hz
      refine ⟨hS j hz, ?_⟩
      obtain ⟨y, _, hty, rfl⟩ := hz
      exact 𝓢.time_chart_apply _ _
    exact le_iSup_of_le k (le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le ht
      (le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le hSt (le_iSup_of_le hd le_rfl)))))))
  · exact 𝓢.sliceVolume_mono inter_subset_left

end RicciFlow.Geometry.RicciFlowSpacetime
