/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPastPoleCoverWindow

/-! # Recovering strict-past covers from full-flow balls with terminal centers -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow
open scoped NNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {h : ℝ} (Q : MetricFlowPair.{u} (Iic h)) (full : Q.times = Iic h)

/-- The original spacetime point of a strict-past point, with its time unchanged. -/
def closedPastOriginalPoint (x : (closedLimitStrictPast Q full).SpaceTime) : Q.flow.SpaceTime :=
  ⟨⟨x.time, full.ge (mem_Iic.mpr (mem_Iio.mp x.time.2).le)⟩, x.point⟩

/-- If two strict-past points belong to the same full-flow ball, a ball
centered at the first point with twice its radius contains the second.
The original center can be the terminal pole. -/
theorem closedPast_mem_double_ball_of_common_ball
    (x y : (closedLimitStrictPast Q full).SpaceTime) (c : Q.flow.SpaceTime) (r : ℝ≥0)
    (hx : closedPastOriginalPoint Q full x ∈ Q.flow.starBall c r)
    (hy : closedPastOriginalPoint Q full y ∈ Q.flow.starBall c r) :
    y ∈ (closedLimitStrictPast Q full).starBall x (2 * r) := by
  obtain ⟨hc, hxc⟩ := mem_iUnion.mp hx
  obtain ⟨_, hyc⟩ := mem_iUnion.mp hy
  have ht : (x.time : ℝ) - ((2 * r) ^ 2 : ℝ≥0) ∈ Iio h :=
    (sub_le_self _ (NNReal.coe_nonneg _)).trans_lt x.time.2
  have htQ := full.ge (mem_Iic.mpr (mem_Iio.mp ht).le)
  have htimes : r ^ 2 + r ^ 2 ≤ (2 * r) ^ 2 := by
    calc
      r ^ 2 + r ^ 2 = 2 * (r ^ 2) := (two_mul _).symm
      _ ≤ 4 * (r ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) bot_le
      _ = (2 * r) ^ 2 := by ring
  have h := Q.flow.parabolicNeighborhood_subset_reverse_of_le (closedPastOriginalPoint Q full x)
    c r (r ^ 2) (r ^ 2) (2 * r) ((2 * r) ^ 2) ((2 * r) ^ 2) le_rfl htimes htimes hc htQ hxc hyc
  exact mem_iUnion.mpr ⟨ht, h⟩

/-- A finite cover in the ambient flow gives a strict-past cover by at most
as many balls, all now centered in the set itself. Only balls which meet the
set are retained. The result also covers the empty set. -/
theorem exists_closedPast_recentered_cover
    (S : Set (closedLimitStrictPast Q full).SpaceTime) (r : ℝ≥0) (C : Finset Q.flow.SpaceTime)
    (hcov : closedPastOriginalPoint Q full '' S ⊆ ⋃ c ∈ C, Q.flow.starBall c r) :
    ∃ D : Finset (closedLimitStrictPast Q full).SpaceTime, D.card ≤ C.card ∧
      (∀ x ∈ D, x ∈ S) ∧ S ⊆ ⋃ x ∈ D, (closedLimitStrictPast Q full).starBall x (2 * r) := by
  classical
  let D := C.filter (fun c => ∃ x ∈ S, closedPastOriginalPoint Q full x ∈ Q.flow.starBall c r)
  have hhit (c : D) : ∃ x ∈ S, closedPastOriginalPoint Q full x ∈ Q.flow.starBall c.val r :=
    (Finset.mem_filter.mp c.property).2
  let center := fun c : D => Classical.choose (hhit c)
  have hs (c : D) := Classical.choose_spec (hhit c)
  refine ⟨D.attach.image center, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans ((by simp : D.attach.card ≤ D.card).trans
      (Finset.card_filter_le _ _))
  · intro x hx
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hs c).1
  · intro y hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hcov (mem_image_of_mem _ hy))
    let c' : D := ⟨c, Finset.mem_filter.mpr ⟨hc, y, hy, hyc⟩⟩
    exact mem_iUnion₂.mpr ⟨center c', Finset.mem_image_of_mem center (Finset.mem_attach D c'),
      closedPast_mem_double_ball_of_common_ball Q full (center c') y c r (hs c').2 hyc⟩

end RicciFlow.VolumeDichotomy
