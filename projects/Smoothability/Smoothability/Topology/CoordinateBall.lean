/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.BallRetractionAway

/-! # Actual coordinate balls with compact closure inside a chart -/

@[expose] public section

noncomputable section

open Set Metric ContinuousMap

namespace Smoothability

variable (X E : Type*) [TopologicalSpace X] [NormedAddCommGroup E]

/-- A positive-radius Euclidean ball in an actual topological chart, with its closed ball
contained in the chart target. -/
structure CoordinateBall where
  chart : OpenPartialHomeomorph X E
  radius : ℝ
  radius_pos : 0 < radius
  closedBall_subset_target : closedBall (0 : E) radius ⊆ chart.target

namespace CoordinateBall

variable {X E} (B : CoordinateBall X E)

/-- The open coordinate ball in the ambient space. -/
def interior : Set X := B.chart.symm '' ball (0 : E) B.radius

/-- The closed coordinate ball in the ambient space. -/
def closedSet : Set X := B.chart.symm '' closedBall (0 : E) B.radius

/-- The center of the coordinate ball in the ambient space. -/
def center : X := B.chart.symm 0

theorem interior_subset_closedSet : B.interior ⊆ B.closedSet :=
  image_mono ball_subset_closedBall

theorem center_mem_interior : B.center ∈ B.interior :=
  ⟨0, mem_ball_self B.radius_pos, rfl⟩

theorem center_mem_closedSet : B.center ∈ B.closedSet :=
  B.interior_subset_closedSet B.center_mem_interior

theorem isOpen_interior : IsOpen B.interior :=
  B.chart.isOpen_image_symm_of_subset_target isOpen_ball
    (ball_subset_closedBall.trans B.closedBall_subset_target)

variable [ProperSpace E]

theorem isCompact_closedSet : IsCompact B.closedSet :=
  (isCompact_closedBall (0 : E) B.radius).image_of_continuousOn
    (B.chart.continuousOn_symm.mono B.closedBall_subset_target)

variable [T2Space X]

theorem isClosed_closedSet : IsClosed B.closedSet := B.isCompact_closedSet.isClosed

variable [NormedSpace ℝ E]

/-- Replacing this ball by its center preserves the actual inclusion up to homotopy,
even in the presence of a disjoint deleted region. -/
theorem exists_complement_homotopyEquiv_away {K F : Set X}
    (hKF : K ⊆ F) (hF : IsClosed F) (hdisj : Disjoint B.closedSet F) :
    ∃ e : ↥((K ∪ B.interior)ᶜ) ≃ₕ ↥((K ∪ {B.center})ᶜ),
      ∀ x, (e x : X) = x :=
  exists_chartBall_complement_homotopyEquiv_away B.chart B.radius_pos
    B.closedBall_subset_target hKF hF hdisj

end CoordinateBall

end Smoothability
