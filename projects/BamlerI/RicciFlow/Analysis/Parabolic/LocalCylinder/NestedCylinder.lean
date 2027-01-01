/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-! # Uniform local cylinders inside two nested comparison cylinders -/
set_option autoImplicit false
noncomputable section
open Set Metric
namespace RicciFlow.Analysis.Parabolic.LocalCylinder

/-- The intermediate radius for one step of the finite jet induction. -/
def nestedJetRadius (R r : ℝ) : ℝ := (R + r) / 2

/-- A radius uniform over every point of the smaller cylinder. -/
def nestedJetStepRadius (R r : ℝ) : ℝ := (R - r) / 4

/-- The intermediate and local radii are positive and preserve strict spatial
room, with a local radius at most one when the outer radius is at most one. -/
theorem nestedJetRadii_bounds {R r : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1) :
    0 < nestedJetRadius R r ∧ nestedJetRadius R r < R ∧ r < nestedJetRadius R r ∧
      0 < nestedJetStepRadius R r ∧ nestedJetStepRadius R r ≤ 1 ∧
        r + nestedJetStepRadius R r < nestedJetRadius R r := by
  dsimp [nestedJetRadius, nestedJetStepRadius]
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Every point of the smaller closed cylinder has a full backward local
cylinder inside the intermediate one, uniformly in the point, including at
the top time. The spatial inclusion has a strict margin. -/
theorem nestedJetCylinder_subset {E : Type*} [PseudoMetricSpace E]
    {R r b t : ℝ} (hr : 0 < r) (hrR : r < R) {x₀ x : E}
    (ht : t ∈ Icc (b - r ^ 2) b) (hx : x ∈ closedBall x₀ r) :
    closedBall x (nestedJetStepRadius R r) ⊆ ball x₀ (nestedJetRadius R r) ∧
      Icc (t - nestedJetStepRadius R r ^ 2) t ⊆
        Icc (b - nestedJetRadius R r ^ 2) b := by
  constructor
  · intro y hy
    have hxy := mem_closedBall.mp hy
    have hx0 := mem_closedBall.mp hx
    have hd := dist_triangle y x x₀
    apply mem_ball.mpr
    dsimp [nestedJetStepRadius] at hxy
    dsimp [nestedJetRadius]
    linarith
  · intro s hs
    have hgap : r ^ 2 + nestedJetStepRadius R r ^ 2 ≤ nestedJetRadius R r ^ 2 := by
      dsimp [nestedJetStepRadius, nestedJetRadius]
      nlinarith [sq_nonneg (R - r), mul_pos hr (sub_pos.mpr hrR)]
    exact ⟨by linarith [hs.1, ht.1], hs.2.trans ht.2⟩

end RicciFlow.Analysis.Parabolic.LocalCylinder
