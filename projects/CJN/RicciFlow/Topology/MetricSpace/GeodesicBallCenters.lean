/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.SourceRadialBallApproximation
import RicciFlow.CheegerNaber2015.AlmostSplitting.GromovHausdorffSplitting

/-!
Closed-ball Gromov-Hausdorff control under a change of center in a geodesic space.
-/

noncomputable section
open Set GromovHausdorff
open scoped NNReal
namespace Metric
/-- Equal-radius closed balls in a proper geodesic space have GH distance
at most the distance between their centers. -/
theorem ghDistClosedBalls_le_center_distance_of_geodesics
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (hseg : ∀ p q : X, ∃ γ : Path p q,
      ∀ s t, dist (γ s) (γ t) = dist s t * dist p q)
    (p q : X) (R : ℝ≥0) : ghDistClosedBalls p q R ≤ dist p q := by
  have hnear (a b : X) : ∀ x ∈ closedBall a (R : ℝ),
      ∃ y ∈ closedBall b (R : ℝ), dist x y ≤ dist a b := by
    intro x hx
    obtain ⟨γ, hγ⟩ := hseg b x
    obtain ⟨y, hy, hdist⟩ := exists_radial_point_of_geodesic b x γ hγ (R : ℝ) R.property
    refine ⟨y, hy.trans_le (min_le_left _ _), ?_⟩
    rw [dist_comm x y, hdist, max_le_iff]
    have hh := dist_triangle x a b
    exact ⟨by have hx' : dist x a ≤ (R : ℝ) := hx; linarith only [hh, hx'], dist_nonneg⟩
  have hhaus : hausdorffDist (closedBall p (R : ℝ)) (closedBall q (R : ℝ)) ≤ dist p q :=
    hausdorffDist_le_of_mem_dist dist_nonneg (hnear p q)
      (by simpa only [dist_comm q p] using hnear q p)
  let : Nonempty (closedBall p (R : ℝ)) := ⟨⟨p, mem_closedBall_self R.property⟩⟩
  let : Nonempty (closedBall q (R : ℝ)) := ⟨⟨q, mem_closedBall_self R.property⟩⟩
  have hgh := ghDist_le_hausdorffDist
    (show Isometry (Subtype.val : closedBall p (R : ℝ) → X) from isometry_subtype_coe)
    (show Isometry (Subtype.val : closedBall q (R : ℝ) → X) from isometry_subtype_coe)
  have hpRange : range (Subtype.val : closedBall p (R : ℝ) → X) = closedBall p (R : ℝ) := by
    ext x
    simp
  have hqRange : range (Subtype.val : closedBall q (R : ℝ) → X) = closedBall q (R : ℝ) := by
    ext x
    simp
  rw [hpRange, hqRange] at hgh
  exact hgh.trans hhaus
end Metric
