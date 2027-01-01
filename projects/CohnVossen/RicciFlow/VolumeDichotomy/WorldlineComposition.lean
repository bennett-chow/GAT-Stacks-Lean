/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.FlowBoxBasic

/-! # Composition of actual atlas-spacetime worldline maps

This short geometry dependency is also proved upstream in
`MetricFlow.ParabolicLimitExtensionStage`; its proof here avoids importing the
full parabolic compactness-stage dependency closure.
-/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
variable {I : Set ℝ} {X : Type*} [TopologicalSpace X] {S : RicciFlowSpacetime I X}

/-- An actual worldline segment can be read backwards. -/
theorem worldline_survival_reverse {x y : X} {s : ℝ} (h : S.SurvivesTo x s y) :
    S.SurvivesTo y (S.time x) x := by
  have htime : S.time y = s := h.time_eq
  obtain ⟨γ,hγ,hx,hy⟩ := h
  exact ⟨γ, by rw [htime,uIcc_comm]; exact hγ, by rw [htime]; exact hy, hx⟩

/-- Actual worldline survival composes without an ordinary-flow assumption. -/
theorem worldline_survival_compose {x y z : X} {s t : ℝ}
    (h : S.SurvivesTo x s y) (k : S.SurvivesTo y t z) : S.SurvivesTo x t z := by
  have hr := worldline_survival_reverse h
  exact ⟨S.survivalPoint y, isWorldlineOn_survivalPoint
    ((S.ordConnected_survivalTimes y).uIcc_subset hr.mem_survivalTimes k.mem_survivalTimes),
    hr.survivalPoint_eq, k.survivalPoint_eq⟩

/-- Two points of one worldline have exactly the same maximal time domain. -/
theorem worldline_survivalTimes_eq {x y : X} {s : ℝ} (h : S.SurvivesTo x s y) :
    S.survivalTimes x = S.survivalTimes y := by
  ext t
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z, worldline_survival_compose (worldline_survival_reverse h) hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨z, worldline_survival_compose h hz⟩

/-- The genuine survival map satisfies the flow cocycle wherever it is defined. -/
theorem worldline_survivalPoint_compose {x : X} {s t : ℝ}
    (hs : s ∈ S.survivalTimes x) (ht : t ∈ S.survivalTimes x) :
    S.survivalPoint (S.survivalPoint x s) t = S.survivalPoint x t := by
  have hxy := S.survivesTo_survivalPoint hs
  have hty : t ∈ S.survivalTimes (S.survivalPoint x s) := worldline_survivalTimes_eq hxy ▸ ht
  exact (worldline_survival_compose hxy (S.survivesTo_survivalPoint hty)).survivalPoint_eq.symm

end RicciFlow.VolumeDichotomy
