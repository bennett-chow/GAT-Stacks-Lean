/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.ClosedVariableTube
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Measurability and interior identity for a raw truncated tube

The raw tube need not be relatively closed in the
outer ball. Rational closed-radius center truncations express it as a
countable union of closed tubes, which is enough for Borel measurability.
No openness assertion is made for the raw outer complement.
Source: Chapter8, `l:annular_regions:raw_tube_measurable`, working book v105.
-/

open Set Metric

namespace Metric

variable {X : Type*} [PseudoMetricSpace X] [ProperSpace X]

/-- A continuous bounded-radius tube over an open-ball truncation of a closed
carrier is measurable. The center set itself need not be closed. -/
theorem measurableSet_biUnion_closedBall_inter_ball_of_continuousOn
    [MeasurableSpace X] [BorelSpace X]
    {K : Set X} {ρ : X → ℝ} {o : X} {R b : ℝ}
    (hK : IsClosed K) (hρ : ContinuousOn ρ K)
    (hbound : ∀ y ∈ K, ρ y ≤ b) :
    MeasurableSet (⋃ y ∈ K ∩ ball o R, closedBall y (ρ y)) := by
  classical
  let V : ℚ → Set X := fun q =>
    ⋃ y ∈ K ∩ closedBall o (q : ℝ), closedBall y (ρ y)
  have hV (q : ℚ) : IsClosed (V q) := by
    exact isClosed_biUnion_closedBall_of_continuousOn
      (hK.inter isClosed_closedBall) (hρ.mono inter_subset_left)
      (fun y hy => hbound y hy.1)
  have hdecomp :
      (⋃ y ∈ K ∩ ball o R, closedBall y (ρ y)) =
        ⋃ (q : ℚ) (_ : (q : ℝ) < R), V q := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hz⟩ := mem_iUnion.mp hz
      obtain ⟨hy, hzy⟩ := mem_iUnion.mp hz
      obtain ⟨q, hyq, hqR⟩ := exists_rat_btwn (mem_ball.mp hy.2)
      refine mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqR, ?_⟩⟩
      exact mem_iUnion.mpr ⟨y,
        mem_iUnion.mpr ⟨⟨hy.1, mem_closedBall.mpr hyq.le⟩, hzy⟩⟩
    · intro hz
      obtain ⟨q, hz⟩ := mem_iUnion.mp hz
      obtain ⟨hqR, hz⟩ := mem_iUnion.mp hz
      obtain ⟨y, hz⟩ := mem_iUnion.mp hz
      obtain ⟨hy, hzy⟩ := mem_iUnion.mp hz
      refine mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨⟨hy.1, ?_⟩, hzy⟩⟩
      exact mem_ball.mpr ((mem_closedBall.mp hy.2).trans_lt hqR)
  rw [hdecomp]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => (hV q).measurableSet

/-- The literal complement of the tube centered only on the truncated carrier
is Borel, although it need not be open. -/
theorem measurableSet_ball_sdiff_biUnion_closedBall_inter_ball
    [MeasurableSpace X] [BorelSpace X]
    {K : Set X} {ρ : X → ℝ} {o : X} {R b : ℝ}
    (hK : IsClosed K) (hρ : ContinuousOn ρ K)
    (hbound : ∀ y ∈ K, ρ y ≤ b) :
    MeasurableSet (ball o R \ ⋃ y ∈ K ∩ ball o R, closedBall y (ρ y)) := by
  exact isOpen_ball.measurableSet.diff
    (measurableSet_biUnion_closedBall_inter_ball_of_continuousOn hK hρ hbound)

end Metric
