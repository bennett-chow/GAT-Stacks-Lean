/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SetDistance

/-!
# Approximation of actual Riemannian set separation

Nonempty sets in a preconnected manifold contain pairs whose actual
distance approximates their separation from above. No closedness or
attainment of the infimum is required.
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

/-- Two nonempty sets admit points whose actual Riemannian distance lies
between their separation and that separation plus any positive error. -/
theorem exists_pair_riemannianDist_lt_setDist_add
    (g : SmoothRiemannianMetric I M) {A B : Set M}
    (hA : A.Nonempty) (hB : B.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ A, ∃ y ∈ B,
      riemannianSetDist g A B ≤ (riemannianEDistOf g x y).toReal ∧
        (riemannianEDistOf g x y).toReal < riemannianSetDist g A B + ε := by
  have hex : ∃ x ∈ A, ∃ y ∈ B,
      (riemannianEDistOf g x y).toReal < riemannianSetDist g A B + ε := by
    by_contra hn
    have hle : riemannianSetDist g A B + ε ≤ riemannianSetDist g A B :=
      le_riemannianSetDist g hA hB (fun x hx y hy =>
        le_of_not_gt (fun hxy => hn ⟨x, hx, y, hy, hxy⟩))
    exact (not_le_of_gt (lt_add_of_pos_right _ hε)) hle
  obtain ⟨x, hx, y, hy, hxy⟩ := hex
  exact ⟨x, hx, y, hy,
    ENNReal.toReal_mono (riemannianEDistOf_ne_top g x y)
      (riemannianSetEDist_le_of_mem g hx hy), hxy⟩

end DifferentialGeometry
