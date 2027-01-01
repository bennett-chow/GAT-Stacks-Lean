/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Squeezing a quantity whose square is bounded by a vanishing product

A Cauchy–Schwarz estimate often bounds the square of an error by a product
`‖x‖² ≤ u · p`, where `u` is an unknown mass with a known limit and `p` is a loss
tending to zero. Then the error tends to zero: `‖x‖ = √‖x‖² ≤ √(u p)` and
`u p → a · 0 = 0`. No sign condition on `p` is needed, because the bound itself
forces `u p ≥ 0` wherever it holds. For real `x`, apply it with
`simpa only [Real.norm_eq_abs, sq_abs] using h` on the bound `x² ≤ u p`.
-/

namespace RicciFlow.Analysis

open Filter
open scoped Topology

/-- If eventually `‖x‖² ≤ u · p`, with `u` convergent and `p → 0`, then `x → 0`. -/
theorem tendsto_zero_of_sq_le_mul {α E : Type*} [SeminormedAddGroup E] {l : Filter α}
    {x : α → E} {u p : α → ℝ} {a : ℝ} (hu : Tendsto u l (𝓝 a)) (hp : Tendsto p l (𝓝 0))
    (h : ∀ᶠ s in l, ‖x s‖ ^ 2 ≤ u s * p s) :
    Tendsto x l (𝓝 0) := by
  have hup : Tendsto (fun s => √(u s * p s)) l (𝓝 0) := by
    simpa using (hu.mul hp).sqrt
  refine squeeze_zero_norm' ?_ hup
  filter_upwards [h] with s hs
  rw [← Real.sqrt_sq (norm_nonneg (x s))]
  exact Real.sqrt_le_sqrt hs

end RicciFlow.Analysis
