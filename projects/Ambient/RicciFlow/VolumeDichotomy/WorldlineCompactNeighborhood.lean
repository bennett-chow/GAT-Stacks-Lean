/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.FlowBox

/-! # Uniform flow neighborhoods of actual compact slice sets -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
variable {I : Set ℝ} {X : Type*} [TopologicalSpace X] (S : RicciFlowSpacetime I X)

/-- Any compact subset of an interior slice has one open spatial neighborhood
whose points all survive on one common closed two-sided time window. This
supports actual transport of compact paths and complete metric balls. -/
theorem worldline_exists_open_uniform_neighborhood {t : ℝ} (ht : t ∈ interior I)
    {K : Set (S.slice t)} (hK : IsCompact K) :
    ∃ ε > 0, ∃ U : Set (S.slice t), IsOpen U ∧ K ⊆ U ∧
      Icc (t-ε) (t+ε) ⊆ I ∧
      ∀ y ∈ U, Icc (t-ε) (t+ε) ⊆ S.survivalTimes y := by
  obtain ⟨δ,hδ,hsurv⟩ := S.exists_pos_forall_survival_near_of_isCompact hK
  obtain ⟨η,hη,hηI⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  rw [Real.ball_eq_Ioo] at hηI
  let ε := min δ η / 2
  have hε : 0 < ε := div_pos (lt_min hδ hη) (by norm_num)
  have hεδ : ε < δ := by dsimp only [ε]; linarith [min_le_left δ η]
  have hεη : ε < η := by dsimp only [ε]; linarith [min_le_right δ η]
  have hwindow : Icc (t-ε) (t+ε) ⊆ I := fun s hs =>
    hηI ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let U := {y : S.slice t | t-ε ∈ S.survivalTimes y ∧ t+ε ∈ S.survivalTimes y}
  refine ⟨ε,hε,U, ?_, ?_, hwindow, ?_⟩
  · exact (S.isOpen_setOf_mem_survivalTimes t (t-ε)).inter
      (S.isOpen_setOf_mem_survivalTimes t (t+ε))
  · intro y hy
    exact ⟨hsurv y hy ⟨⟨by linarith,by linarith⟩,hwindow (left_mem_Icc.mpr (by linarith))⟩,
      hsurv y hy ⟨⟨by linarith,by linarith⟩,hwindow (right_mem_Icc.mpr (by linarith))⟩⟩
  · intro y hy
    exact (S.ordConnected_survivalTimes y).out hy.1 hy.2

end RicciFlow.VolumeDichotomy
