/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.CompletedBallGH
import RicciFlow.Geometry.Metric.EuclideanCone.BallCompletion
import RicciFlow.CheegerJiangNaber.Strata.Measurability

/-! A precise completion interpretation of the open-ball notation in CJN
Definition 1.3. Both the source and model ball completions are accounted for. -/

noncomputable section
open Set Metric
open scoped NNReal
universe u

namespace Metric
variable {X : Type u} [MetricSpace X] [ProperSpace X]

theorem isQuantitativelySymmetric_iff_completedOpenBalls
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (k : ℕ) (ε : ℝ) (r : ℝ≥0) (hr : 0 < r) (x : X) :
    IsQuantitativelySymmetric k ε r x ↔
      ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z),
        ghDistCompletedOpenBalls x (SplitCone.vertex : SplitCone k Z) r hr
          (closure_ball_eq_closedBall_of_geodesic hseg x hr)
          (SplitCone.closure_ball_vertex_eq_closedBall hr) < ε * (r : ℝ) := by
  simp only [ghDistCompletedOpenBalls_eq_closed, IsQuantitativelySymmetric]

end Metric
