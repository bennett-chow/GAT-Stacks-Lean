/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.AxisPacking
import RicciFlow.CheegerNaber2015.Stratification.ConeBallMaps

/-! Dimension-sensitive covers of subsets concentrated near the image of a cone chart's axis. -/

noncomputable section

open Set

namespace Metric

variable {M Z : Type*} [MetricSpace M] [MetricSpace Z] {p : M} {k : ℕ}

/-- All centers can be chosen in the covered subset, even if that subset is not closed.
The packing takes place only in the Euclidean axis. -/
theorem exists_finset_cover_of_axis_tube {r R b e s : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hb : 0 ≤ b) (hs : 0 < s)
    (F : closedBall (SplitCone.vertex : SplitCone k Z) R → closedBall p R)
    (hf : IsBasedBallApproximation hR F e) (U : Set M) (hU : U ⊆ closedBall p r)
    (haxis : ∀ y ∈ U, ∃ a,
      ∃ ha : SplitCone.axis a ∈ closedBall (SplitCone.vertex : SplitCone k Z) R,
      dist y (F ⟨SplitCone.axis a, ha⟩).val ≤ b) :
    ∃ t : Finset M, (t : Set M) ⊆ U ∧ (t.card : ℝ) ≤ ((2 * (r + b + 2 * e) + s) / s) ^ k ∧
      ∀ y ∈ U, ∃ x ∈ t, dist y x ≤ 2 * b + 2 * s + e := by
  classical
  have he : 0 ≤ e := dist_nonneg.trans hf.center
  let V := r + b + 2 * e
  obtain ⟨T, hT, hnet⟩ := exists_finset_axis_cover k (R := V) (by dsimp [V]; positivity) hs
  let o : closedBall (SplitCone.vertex : SplitCone k Z) R :=
    ⟨SplitCone.vertex, mem_closedBall_self hR⟩
  let P (z : EuclideanSpace ℝ (Fin k)) (y : M) :=
    ∃ a, ∃ ha : SplitCone.axis a ∈ closedBall (SplitCone.vertex : SplitCone k Z) R,
      dist y (F ⟨SplitCone.axis a, ha⟩).val ≤ b ∧ dist a z ≤ s
  have hcell (y : M) (hy : y ∈ U) : ∃ z ∈ T, P z y := by
    obtain ⟨a, ha, hya⟩ := haxis y hy
    let v : closedBall (SplitCone.vertex : SplitCone k Z) R := ⟨SplitCone.axis a, ha⟩
    have hd := (abs_le.mp (hf.distortion v o)).1
    have H : dist v o = ‖a‖ := (SplitCone.dist_axis (Z := Z) a 0).trans (dist_zero_right _)
    rw [H] at hd
    have htri := dist_triangle (F v).val y (F o).val
    have hdyp := dist_triangle y p (F o).val
    have hc : dist p (F o).val ≤ e := (dist_comm _ _).trans_le hf.center
    have hyr : dist y p ≤ r := hU hy
    have hdv : dist (F v).val y ≤ b := (dist_comm _ _).trans_le hya
    change -e ≤ dist (F v).val (F o).val - ‖a‖ at hd
    obtain ⟨z, hz, haz⟩ := hnet a (by dsimp [V]; linarith)
    exact ⟨z, hz, a, ha, hya, haz⟩
  let J := T.filter (fun z => ∃ y ∈ U, P z y)
  have hrep (z : J) : ∃ y ∈ U, P z.val y := (Finset.mem_filter.mp z.property).2
  choose c hc hcp using hrep
  let t := J.attach.image c
  refine ⟨t, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (show x ∈ J.attach.image c from hx)
    exact hc z
  · exact (Nat.cast_le.mpr (Finset.card_image_le.trans
      ((show J.attach.card = J.card from Finset.card_attach).le.trans
        (Finset.card_filter_le ..)))).trans hT
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hcell y hy
    let w : J := ⟨z, Finset.mem_filter.mpr ⟨hz, y, hy, hzy⟩⟩
    refine ⟨c w, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
    obtain ⟨a, ha, hya, haz⟩ := hzy
    obtain ⟨d, hd, hcd, hdz⟩ := hcp w
    let v : closedBall (SplitCone.vertex : SplitCone k Z) R := ⟨SplitCone.axis a, ha⟩
    let l : closedBall (SplitCone.vertex : SplitCone k Z) R := ⟨SplitCone.axis d, hd⟩
    have hdist := (abs_le.mp (hf.distortion v l)).2
    have hv : dist v l = dist a d := SplitCone.dist_axis _ _
    rw [hv] at hdist
    have h₁ := dist_triangle y (F v).val (c w)
    have h₂ := dist_triangle (F v).val (F l).val (c w)
    have h₃ := dist_triangle a z d
    have hzd : dist z d ≤ s := (dist_comm _ _).trans_le hdz
    have hlc : dist (F l).val (c w) ≤ b := (dist_comm _ _).trans_le hcd
    change dist (F v).val (F l).val - dist a d ≤ e at hdist
    change dist y (F v).val ≤ b at hya
    linarith

end Metric
