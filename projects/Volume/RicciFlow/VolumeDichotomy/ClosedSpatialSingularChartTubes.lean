/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening

/-! # Coordinate tube volume from spatial covers of the persistent singular set -/
noncomputable section
open Set Function Metric MeasureTheory
open scoped Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Cover centers in the model may lie outside the metric chart. Recenter each occupied
ball at one of its chart points before using the Lipschitz bound. -/
theorem volume_chart_thickening_le_of_spatial_cover
    {X : Type*} [MetricSpace X] {B U : Set X} {r : ℝ} (hr : 0 < r) (C : Finset X)
    (cover : B ⊆ ⋃ c ∈ C, closedBall c r) (f : X → EuclideanSpace ℝ (Fin 4))
    {L : ℝ≥0} (lip : LipschitzOnWith L f U) :
    volume (thickening r (f '' (B ∩ U))) ≤
      C.card * ENNReal.ofReal (((1 + 2 * (L : ℝ)) * r) ^ 4) *
        volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  classical
  let V := EuclideanSpace ℝ (Fin 4)
  let piece (c : X) := (B ∩ U) ∩ closedBall c r
  let p (c : X) : V := if h : (piece c).Nonempty then f h.choose else 0
  let R := (1 + 2 * (L : ℝ)) * r
  have positive : 0 < R := by dsimp [R]; positivity
  have covered : thickening r (f '' (B ∩ U)) ⊆ ⋃ c ∈ C, ball (p c) R := by
    intro z hz
    obtain ⟨_,⟨x,hx,rfl⟩,near⟩ := mem_thickening_iff.mp hz
    obtain ⟨c,hit⟩ := mem_iUnion.mp (cover hx.1)
    obtain ⟨hc,hxc⟩ := mem_iUnion.mp hit
    have occupied : (piece c).Nonempty := ⟨x,hx,hxc⟩
    let y := occupied.choose
    have hy : y ∈ piece c := occupied.choose_spec
    have dxy : dist x y ≤ r + r := (dist_triangle_right x y c).trans
      (add_le_add hxc hy.2)
    have dp : p c = f y := by simp only [p,dite_eq_left occupied,y]
    refine mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hc,?_⟩⟩
    rw [mem_ball,dp]
    calc
      dist z (f y) ≤ dist z (f x) + dist (f x) (f y) := dist_triangle _ _ _
      _ < r + (L : ℝ) * (r+r) := add_lt_add_of_lt_of_le near
        ((lip.dist_le_mul x hx.2 y hy.1.2).trans
          (mul_le_mul_of_nonneg_left dxy L.coe_nonneg))
      _ = R := by dsimp [R]; ring
  have dim : Module.finrank ℝ V = 4 := by simp [V]
  calc
    _ ≤ ∑ c ∈ C, volume (ball (p c) R) :=
      (measure_mono covered).trans (measure_biUnion_finset_le _ _)
    _ = _ := by
      simp only [MeasureTheory.Measure.addHaar_ball_of_pos volume _ positive,
        dim,Finset.sum_const,nsmul_eq_mul,R,mul_assoc]

end RicciFlow.VolumeDichotomy
