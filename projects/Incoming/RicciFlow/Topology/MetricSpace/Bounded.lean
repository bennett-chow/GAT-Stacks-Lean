/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Fibre diameters under additive distance bounds

A uniform one-sided additive error controls every actual fibre of the given map,
including empty fibres. No compactness or surjectivity assumption is needed.
-/

open Set Metric

namespace Metric

/-- An additive upper distortion bound controls every fibre diameter. This needs no
compactness, nonemptiness, continuity, or surjectivity; empty fibres have diameter zero. -/
theorem diam_fiber_le_of_dist_le_add
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x x' : X, dist x x' ≤ dist (f x) (f x') + ε) (y : Y) :
    diam (f ⁻¹' {y}) ≤ ε := by
  apply diam_le_of_forall_dist_le hε
  intro x hx x' hx'
  have hx : f x = y := hx
  have hx' : f x' = y := hx'
  simpa only [hx, hx', dist_self, zero_add] using h x x'

end Metric
