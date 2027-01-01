/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SetDistanceApproximation

/-!
# Continuous bounds at actual Riemannian set separation

A bound at every pair distance passes to the separation of two nonempty
sets by continuity at that separation. The sets need not be closed and
their separation need not be attained.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PreconnectedSpace M]

/-- A continuous upper bound valid at every actual pair distance remains
valid at the separation, even when no minimizing pair exists. -/
theorem le_at_riemannianSetDist_of_le_pair_distances
    (g : SmoothRiemannianMetric I M) {A B : Set M}
    (hA : A.Nonempty) (hB : B.Nonempty) {F : ℝ → ℝ}
    (hF : ContinuousAt F (riemannianSetDist g A B)) {p : ℝ}
    (hp : ∀ x ∈ A, ∀ y ∈ B, p ≤ F ((riemannianEDistOf g x y).toReal)) :
    p ≤ F (riemannianSetDist g A B) := by
  by_contra hn
  have hgap : 0 < p - F (riemannianSetDist g A B) :=
    sub_pos.mpr (lt_of_not_ge hn)
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp hF) _ hgap
  obtain ⟨x, hx, y, hy, hlo, hhi⟩ :=
    exists_pair_riemannianDist_lt_setDist_add g hA hB hδ
  have hdist : dist (riemannianEDistOf g x y).toReal
      (riemannianSetDist g A B) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith
  have hf := hclose hdist
  rw [Real.dist_eq] at hf
  have hupper := (abs_lt.mp hf).2
  linarith [hp x hx y hy]

end DifferentialGeometry
