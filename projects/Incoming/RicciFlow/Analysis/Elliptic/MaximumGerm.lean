/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Calculus.SmoothMax
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Local properties preserved by the regularized maximum

For a Richberg replacement we use two properties. One is strict
positivity, required everywhere in an open set. The other is smoothness,
which only needs to hold on the regions treated so far.
-/

open Filter Set
open scoped Topology ContDiff

namespace Real

variable {Y : Type*} [TopologicalSpace Y]

/-- A pointwise property depending only on a neighborhood, preserved
under a regularized maximum of two functions having that property. -/
structure IsMaxStableGerm (P : Y → (Y → ℝ) → Prop) : Prop where
  congr : ∀ {y : Y} {f g : Y → ℝ}, f =ᶠ[𝓝 y] g → P y f → P y g
  maximum : ∀ {y : Y} {f g : Y → ℝ} {δ : ℝ}, 0 < δ → P y f → P y g →
    P y (fun x => smoothMax δ (f x) (g x))

/-- Smoothness measured in all the specified charts centered at y. -/
def SmoothInCharts {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (center : I → Y) (chart : I → E → Y) (y : Y) (u : Y → ℝ) : Prop :=
  ∀ i, center i = y → ContDiffAt ℝ ∞ (u ∘ chart i) 0

/-- A regularized maximum preserves smoothness even where both
branches agree. -/
theorem isMaxStableGerm_smoothInCharts {I E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {center : I → Y} {chart : I → E → Y}
    (hc : ∀ i, Tendsto (chart i) (𝓝 0) (𝓝 (center i))) :
    IsMaxStableGerm (SmoothInCharts center chart) := by
  constructor
  · intro y f g e h i hi
    subst y
    exact (h i rfl).congr_of_eventuallyEq (e.symm.comp_tendsto (hc i))
  · intro y f g δ _ hf hg i hi
    exact (smoothMax.contDiff δ).contDiffAt.comp 0 ((hf i hi).prodMk (hg i hi))

/-- The two functions differ by at least the smoothing width.
Thus the larger of them is exactly preserved. -/
theorem smoothMax_eq_right {a b δ : ℝ} (hd : 0 < δ) (gap : a + δ ≤ b) :
    smoothMax δ a b = b := by
  rw [smoothMax.eq_max_of_le hd, max_eq_right (by linarith)]
  exact le_trans (by linarith) (neg_le_abs (a - b))

/-- On a collar the old function is exactly preserved. -/
theorem smoothMax_eq_left {a b δ : ℝ} (hd : 0 < δ) (gap : b + δ ≤ a) :
    smoothMax δ a b = a := by
  rw [smoothMax.comm hd.ne']
  exact smoothMax_eq_right hd gap

end Real
