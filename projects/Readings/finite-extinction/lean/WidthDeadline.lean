/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.WidthComparisonBound

/-! # The disk-width deadline in Chapter 14 -/

open DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open Set

namespace RicciFlow.Book.FiniteExtinction

/-- On a smooth slab with the normalized scalar lower bound, continuous,
nonnegative disk width satisfying the forward difference estimate bounds
the time through which that slab can persist. -/
theorem smooth_width_deadline {a t : ℝ} {W : ℝ → ℝ}
    (ha : 0 ≤ a) (hat : a ≤ t) (continuity : ContinuousOn W (Icc a t))
    (area_nonneg : ∀ s ∈ Icc a t, 0 ≤ W s)
    (comparison : HasWidthForwardDifferenceBoundOn a t W) :
    t ≤ a + extinctionThreshold (4 * a + 1) (4 * W a) / 4 := by
  exact le_extinctionThreshold_of_forwardDifference ha hat continuity area_nonneg comparison

/-- The integrating-factor expression that is nonincreasing along a smooth slab. -/
noncomputable def compensatedWidth (C t w : ℝ) : ℝ :=
  w / (t + C) ^ (3 / 4 : ℝ) + 8 * Real.pi * (t + C) ^ (1 / 4 : ℝ)

/-- Join the smooth comparisons and the downward jumps on a finite path
of components. At stage j + 1, beforeCut records the incoming limiting
width and width records the value on the chosen child. -/
theorem integrated_bound_across_cuts {C : ℝ} (hC : 0 < C) {n : ℕ}
    (time width : Fin (n + 1) → ℝ) (beforeCut : Fin n → ℝ)
    (start : time 0 = 0) (time_nonneg : ∀ j, 0 ≤ time j)
    (smooth : ∀ j, compensatedWidth C (time j.succ) (beforeCut j) ≤
      compensatedWidth C (time j.castSucc) (width j.castSucc))
    (jump : ∀ j, width j.succ ≤ beforeCut j) :
    let t := time (Fin.last n)
    width (Fin.last n) / (t + C) ^ (3 / 4 : ℝ) ≤
      width 0 / C ^ (3 / 4 : ℝ) -
        8 * Real.pi * ((t + C) ^ (1 / 4 : ℝ) - C ^ (1 / 4 : ℝ)) := by
  have decreases : Antitone (fun j => compensatedWidth C (time j) (width j)) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro j
    have weight_nonneg := Real.rpow_nonneg (add_nonneg (time_nonneg j.succ) hC.le) (3 / 4 : ℝ)
    exact (add_le_add_left (div_le_div_of_nonneg_right (jump j) weight_nonneg) _).trans (smooth j)
  have bound := decreases (Fin.zero_le (Fin.last n))
  change compensatedWidth _ _ _ ≤ compensatedWidth _ _ _ at bound
  unfold compensatedWidth at bound
  rw [start, zero_add] at bound
  dsimp only
  linarith

/-- If every component present at time t inherits the integrated comparison
with the same initial width A and curvature constant C, the component type
is empty after the explicit deadline. -/
theorem empty_after_width_deadline {C A t : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (ht : 0 ≤ t) {Component : Type*} (width : Component → ℝ)
    (area_nonneg : ∀ X, 0 ≤ width X)
    (comparison : ∀ X, width X / (t + C) ^ (3 / 4 : ℝ) ≤
      A / C ^ (3 / 4 : ℝ) -
        8 * Real.pi * ((t + C) ^ (1 / 4 : ℝ) - C ^ (1 / 4 : ℝ)))
    (past : extinctionThreshold C A < t) : IsEmpty Component := by
  constructor
  intro X
  have weighted_nonneg : 0 ≤ width X / (t + C) ^ (3 / 4 : ℝ) :=
    div_nonneg (area_nonneg X) (Real.rpow_nonneg (add_nonneg ht hC.le) _)
  have negative := (extinctionThreshold_lt_iff hC hA ht).mp past
  exact (not_lt_of_ge (weighted_nonneg.trans (comparison X))) negative

end RicciFlow.Book.FiniteExtinction
