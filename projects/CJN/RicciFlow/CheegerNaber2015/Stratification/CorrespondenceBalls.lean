/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.TwoCenterCompactness
import RicciFlow.Geometry.Metric.EuclideanCone.RadialPath
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.SourceRadialBallApproximation

/-! Transfer of measured-ball covers and GH control through the original local correspondences. -/

noncomputable section

open Set Filter GromovHausdorff
open scoped NNReal Topology

namespace Metric.BallCorrespondence

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {x : X} {q p : Y} {R S r s δ : ℝ}

/-- The cover of an ambient ball controls the model net, with explicit loss from distortion. -/
theorem hasBallNet (C : BallCorrespondence x q R δ) (hr : r ≤ R)
    (hS : r + δ + dist q p ≤ S) {N : ℕ} (H : HasBallNet p S s N) :
    HasBallNet x r (2 * s + δ) N := by
  choose f hf using fun z : closedBall x r => C.cover_left z (z.property.trans hr)
  have hm (z : closedBall x r) : f z ∈ closedBall p S := by
    have hd := (abs_le.mp (C.distortion (hf z) C.center)).1
    have hz : dist z.val x ≤ r := z.property
    exact (dist_triangle _ q p).trans (by linarith)
  let F (z : closedBall x r) : closedBall p S := ⟨f z, hm z⟩
  obtain ⟨A, hA, hnet⟩ := H
  have hd (a b : closedBall x r) : |dist (F a) (F b) - dist a b| ≤ δ := by
    rw [abs_sub_comm]; exact C.distortion (hf a) (hf b)
  obtain ⟨B, hB, hc⟩ := exists_finset_cover_of_distortion_and_image_cover F hd A
    (fun z => hnet (F z))
  exact ⟨B, hB.trans hA, hc⟩

/-- A based relation on a slightly larger ball controls the canonical compact-ball GH distance.
Radial geodesics are needed only in the first space. -/
theorem ghDistClosedBalls_le [ProperSpace X] [ProperSpace Y] (C : BallCorrespondence x q R δ)
    (r : ℝ≥0) (hr : (r : ℝ) ≤ R) (hδ : δ ≤ r) (hrδ : (r : ℝ) + δ ≤ R)
    (hseg : ∀ z : X, ∃ γ : Path x z, ∀ s t, dist (γ s) (γ t) = dist s t * dist x z) :
    ghDistClosedBalls x q r ≤ 13 * δ / 2 := by
  classical
  choose F hF using fun z : closedBall x R => C.cover_left z z.property
  let f (z : closedBall x R) := if z.val = x then q else F z
  have hf (z : closedBall x R) : C.rel z (f z) := by
    by_cases hz : z.val = x
    · simpa only [f, ite_eq_left hz, hz] using C.center
    · simpa only [f, ite_eq_right hz] using hF z
  have h₀ : f ⟨x, mem_closedBall_self (r.property.trans hr)⟩ = q := by simp [f]
  have hd (z w : closedBall x R) : |dist (f z) (f w) - dist z w| ≤ δ := by
    rw [abs_sub_comm]; exact C.distortion (hf z) (hf w)
  have hn (y : Y) (hy : y ∈ closedBall q r) : ∃ z, dist (f z) y ≤ δ := by
    obtain ⟨a, ha⟩ := C.cover_right y (hy.trans hr)
    have hh := (abs_le.mp (C.distortion ha C.center)).2
    have hrad : dist y q ≤ (r : ℝ) := hy
    let z : closedBall x R := ⟨a, by change dist a x ≤ R; linarith⟩
    have hnear := (abs_le.mp (C.distortion (hf z) ha)).1
    refine ⟨z, ?_⟩
    change -δ ≤ dist a a - dist (f z) y at hnear
    rw [dist_self] at hnear
    linarith
  exact (ghDist_closedBall_le_of_source_radial_geodesics x q r.property hr hδ hseg f h₀ hd hn).trans
    (by linarith)

end Metric.BallCorrespondence
