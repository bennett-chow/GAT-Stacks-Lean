/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Real.Sqrt
import RicciFlow.Analysis.Selection.RadialDoubling

/-!
# Radial selection for a nonnegative curvature function

The square-root specialization of radial doubling gives the factor-four
estimate used by Perelman's point picking. This theorem is about scalar
functions; geometric cylinder containment is a separate result.
-/

open Set

namespace RicciFlow.Analysis

/-- A bounded nonnegative curvature function admits factor-four control on a
radially controlled earlier region, retaining its precise radial budget. -/
theorem exists_radial_curvature_point
    {X T : Type*} [Preorder T] (S : Set X)
    (curvature radial : X → ℝ) (time : X → T)
    (hbounded : BddAbove (curvature '' S))
    (hnonneg : ∀ x ∈ S, 0 ≤ curvature x)
    {x₀ : X} (hx₀ : x₀ ∈ S) (hx₀_pos : 0 < curvature x₀)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ x ∈ S, time x ≤ time x₀ ∧ curvature x₀ ≤ curvature x ∧
      radial x + 2 * A / Real.sqrt (curvature x) ≤
        radial x₀ + 2 * A / Real.sqrt (curvature x₀) ∧
      ∀ y ∈ S, time y ≤ time x →
        radial y ≤ radial x + A / Real.sqrt (curvature x) →
          curvature y ≤ 4 * curvature x := by
  obtain ⟨B, hB⟩ := hbounded
  have hsqrt : BddAbove ((fun x => Real.sqrt (curvature x)) '' S) := by
    refine ⟨Real.sqrt B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Real.sqrt_le_sqrt (hB (mem_image_of_mem curvature hx))
  obtain ⟨x, hx, htime, hheight, hbudget, hcontrol⟩ :=
    exists_radial_doubling_point S (fun x => Real.sqrt (curvature x))
      radial time hsqrt hx₀ (Real.sqrt_pos.2 hx₀_pos) hA
  have hcurv : curvature x₀ ≤ curvature x :=
    (Real.sqrt_le_sqrt_iff (hnonneg x hx)).1 hheight
  refine ⟨x, hx, htime, hcurv, hbudget, ?_⟩
  intro y hy hyt hyr
  have hle := hcontrol y hy hyt hyr
  have hsqy := Real.sq_sqrt (hnonneg y hy)
  have hsqx := Real.sq_sqrt (hnonneg x hx)
  nlinarith [Real.sqrt_nonneg (curvature y), Real.sqrt_nonneg (curvature x)]

end RicciFlow.Analysis
