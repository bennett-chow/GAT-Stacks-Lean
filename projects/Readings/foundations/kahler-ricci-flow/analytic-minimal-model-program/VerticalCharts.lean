/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StripProfile

/-! # A current chart over each point of a profile

The chart can depend on the point. In contrast with mixed tests,
this calculation only examines the profile at its center.
-/

open Set

namespace MeasureTheory

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {R : ℝ} {u : X → ℝ → ℝ}

/-- At each spatial point the parameter profile agrees in the closed
strip with a slice of a positive joint current. -/
def HasVerticalCharts (μ : Measure E) (R : ℝ) (u : X → ℝ → ℝ) : Prop :=
  ∀ x, ∃ (U : Set E) (z : E) (J : E →L[ℝ] E) (b : E → E → ℝ) (V : E → ℝ → ℝ),
    IsOpen U ∧ z ∈ U ∧ b z 0 = 0 ∧ HasPositiveJointCurrent μ U R J b V ∧
      EqOn (u x) (V z) (Icc (-R) R)

/-- Transfer convexity across the chart agreement, including at
the two endpoints of the parameter interval. -/
theorem HasVerticalCharts.convex [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (charts : HasVerticalCharts μ R u)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] [ν.IsOpenPosMeasure]
    (x : X) : ConvexOn ℝ (Icc (-R) R) (u x) := by
  obtain ⟨U, z, J, b, V, ho, hz, zero, cur, eq⟩ := charts x
  exact (cur.convex_profile ho hz zero ν).congr eq.symm

end MeasureTheory
