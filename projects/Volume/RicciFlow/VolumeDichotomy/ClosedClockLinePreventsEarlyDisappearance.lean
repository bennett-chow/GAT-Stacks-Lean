/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedClockDensityFloorBeforeDisappearance
import RicciFlow.VolumeDichotomy.ClosedClockPotentialValue
import RicciFlow.Bamler.Spacetime.OpenParabolic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A surviving center excludes disappearance of its distinguished density -/
noncomputable section
open Set DifferentialGeometry RicciFlow.Geometry
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- An open transported ball cannot have uniformly vanishing density at finite
negative time if the age-weighted potential is decreasing on its center worldline. -/
theorem decreasing_clock_potential_excludes_disappearing_ball {I : Set ℝ} {X : Type*}
    [TopologicalSpace X] (M : RicciFlowSpacetime I X) (x : X) (n : ℕ) (W : ℝ) (v : X → ℝ)
    {T r : ℝ} (before : M.time x < T) (neg : T < 0) (rp : 0 < r)
    (surv : Ico (M.time x) T ⊆ M.survivalTimes x)
    (pos : ∀ t ∈ Ico (M.time x) T, 0 < v (M.survivalPoint x t))
    (clock : ∀ t ∈ Ico (M.time x) T, ∃ d ≤ 0, HasDerivAt
      (fun q => ageWeightedClockPotentialValue n W q (v (M.survivalPoint x q))) d t) :
    ¬ M.SupTendstoZero (M.sliceBall x r) T v := by
  let J := Ico (M.time x) T
  let g (q : ℝ) := ageWeightedClockPotentialValue n W q (v (M.survivalPoint x q))
  have diff (t : ℝ) (ht : t ∈ J) : DifferentiableAt ℝ g t ∧ deriv g t ≤ 0 := by
    obtain ⟨d,sign,hd⟩ := clock t ht
    exact ⟨hd.differentiableAt,hd.deriv.trans_le sign⟩
  have mono : AntitoneOn g J := antitoneOn_of_deriv_nonpos (convex_Ico _ _)
    (fun t ht => (diff t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (diff t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht => (diff t (interior_subset ht)).2)
  obtain ⟨m,mp,floor⟩ := density_floor_of_age_weighted_clock_bound n W
    (fun q => v (M.survivalPoint x q)) neg pos
    (fun t ht => mono (left_mem_Ico.mpr before) ht ht.1)
  intro vanishes
  obtain ⟨δ,dp,tiny⟩ := vanishes m mp
  obtain ⟨q,lo,hi⟩ := exists_between (max_lt before (sub_lt_self T dp))
  have hq : q ∈ J := ⟨((le_max_left _ _).trans_lt lo).le,hi⟩
  have small := tiny q ⟨(le_max_right _ _).trans_lt lo,hi⟩ x (M.mem_sliceBall_self rp)
    (M.survivalPoint x q) (M.survivesTo_survivalPoint (surv hq))
  exact (not_lt_of_ge (floor q hq)) small

end RicciFlow.VolumeDichotomy
