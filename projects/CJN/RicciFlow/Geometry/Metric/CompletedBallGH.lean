/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.BallCompletion
import RicciFlow.CheegerNaber2015.AlmostSplitting.GromovHausdorffSplitting

/-! The GH distance between completed open balls agrees with compact closed-ball
GH distance whenever the open balls are dense in their closed counterparts. -/

noncomputable section
open Set UniformSpace GromovHausdorff
open scoped NNReal

namespace Metric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]

/-- GH distance of the metric completions of two positive open balls. The closure
hypotheses identify their completions as compact metric spaces. -/
def ghDistCompletedOpenBalls (x : X) (y : Y) (R : ℝ≥0) (hR : 0 < R)
    (hx : closure (ball x R) = closedBall x R)
    (hy : closure (ball y R) = closedBall y R) : ℝ :=
  let eX := openBallCompletionIsometryOfClosure x R hx
  let eY := openBallCompletionIsometryOfClosure y R hy
  letI : Nonempty (Completion (ball x R)) :=
    ⟨((⟨x, mem_ball_self hR⟩ : ball x R) : Completion (ball x R))⟩
  letI : Nonempty (Completion (ball y R)) :=
    ⟨((⟨y, mem_ball_self hR⟩ : ball y R) : Completion (ball y R))⟩
  letI : CompactSpace (closedBall x R) := isCompact_iff_compactSpace.mp (isCompact_closedBall x R)
  letI : CompactSpace (closedBall y R) := isCompact_iff_compactSpace.mp (isCompact_closedBall y R)
  letI : CompactSpace (Completion (ball x R)) := eX.symm.toHomeomorph.compactSpace
  letI : CompactSpace (Completion (ball y R)) := eY.symm.toHomeomorph.compactSpace
  ghDist (Completion (ball x R)) (Completion (ball y R))

theorem ghDistCompletedOpenBalls_eq_closed (x : X) (y : Y) (R : ℝ≥0) (hR : 0 < R)
    (hx : closure (ball x R) = closedBall x R)
    (hy : closure (ball y R) = closedBall y R) :
    ghDistCompletedOpenBalls x y R hR hx hy = ghDistClosedBalls x y R := by
  let eX := openBallCompletionIsometryOfClosure x R hx
  let eY := openBallCompletionIsometryOfClosure y R hy
  let : Nonempty (closedBall x R) := ⟨⟨x, mem_closedBall_self R.property⟩⟩
  let : Nonempty (closedBall y R) := ⟨⟨y, mem_closedBall_self R.property⟩⟩
  let : Nonempty (Completion (ball x R)) :=
    ⟨((⟨x, mem_ball_self hR⟩ : ball x R) : Completion (ball x R))⟩
  let : Nonempty (Completion (ball y R)) :=
    ⟨((⟨y, mem_ball_self hR⟩ : ball y R) : Completion (ball y R))⟩
  let : CompactSpace (closedBall x R) := isCompact_iff_compactSpace.mp (isCompact_closedBall x R)
  let : CompactSpace (closedBall y R) := isCompact_iff_compactSpace.mp (isCompact_closedBall y R)
  let : CompactSpace (Completion (ball x R)) := eX.symm.toHomeomorph.compactSpace
  let : CompactSpace (Completion (ball y R)) := eY.symm.toHomeomorph.compactSpace
  simp only [ghDistCompletedOpenBalls, ghDistClosedBalls, ghDist]
  apply congrArg₂ dist
  · exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
      ⟨openBallCompletionIsometryOfClosure x R hx⟩
  · exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
      ⟨openBallCompletionIsometryOfClosure y R hy⟩

end Metric
