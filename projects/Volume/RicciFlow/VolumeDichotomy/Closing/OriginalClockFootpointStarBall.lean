/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.OriginalClockFootpointSpatial
import RicciFlow.Bamler.MetricFlow.ParabolicBall

/-! # One actual terminal star ball encloses the entire enlarged window -/
noncomputable section
open Set MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.Closing

/-- The radius is fixed BEFORE every window point. No compactness or
containment is supplied as a hypothesis. Both the original terminal pole and
its prescribed transition kernels are retained. -/
theorem exists_terminal_starBall_containing_same_window {h : ℝ}
    (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)
    (p : Q.flow.Slice ⟨h, full.ge (mem_Iic.mpr le_rfl)⟩)
    (s : Iio h) (A : ℝ≥0) :
    ∃ R : ℝ≥0, 1 ≤ R ∧
      ∃ hb : h - (R^2 : ℝ≥0) ∈ Q.times,
        ∀ y ∈ closedPastPoleCoverWindow Q full p s A,
          (⟨⟨y.time, full.ge (mem_Iic.mpr y.time.2.le)⟩, y.point⟩ : Q.flow.SpaceTime) ∈
            Q.flow.parabolicBall ⟨⟨h, full.ge (mem_Iic.mpr le_rfl)⟩, p⟩ R hb := by
  let T : ℝ≥0 := ⟨h-s, sub_nonneg.mpr s.2.le⟩
  let R : ℝ≥0 := max 1 (A + NNReal.sqrt T)
  have spatial : A ≤ R :=
    (le_add_of_nonneg_right (show 0 ≤ NNReal.sqrt T from bot_le)).trans (le_max_right _ _)
  have root : NNReal.sqrt T ≤ R :=
    (le_add_of_nonneg_left (show 0 ≤ A from bot_le)).trans (le_max_right _ _)
  have temporal : T ≤ R^2 := by
    rw [← NNReal.sq_sqrt T]
    exact pow_le_pow_left₀ (show 0 ≤ NNReal.sqrt T from bot_le) root 2
  have hbR : h - (R^2 : ℝ≥0) ∈ Q.times :=
    full.ge (mem_Iic.mpr (sub_le_self h (R^2).coe_nonneg))
  have hbT : h - (T : ℝ) ∈ Q.times :=
    full.ge (mem_Iic.mpr (sub_le_self h T.coe_nonneg))
  refine ⟨R, le_max_left _ _, hbR, ?_⟩
  intro y hy
  have window :
      (⟨⟨y.time, full.ge (mem_Iic.mpr y.time.2.le)⟩, y.point⟩ : Q.flow.SpaceTime) ∈
        Q.flow.parabolicNeighborhood ⟨⟨h, full.ge (mem_Iic.mpr le_rfl)⟩, p⟩ A T 0 hbT :=
    (mem_closedPastPoleCoverWindow_iff Q full p s A y).mp hy
  exact Q.flow.parabolicNeighborhood_mono _ spatial temporal (show 0 ≤ R^2 from bot_le)
    hbT hbR window

end RicciFlow.VolumeDichotomy.Closing
