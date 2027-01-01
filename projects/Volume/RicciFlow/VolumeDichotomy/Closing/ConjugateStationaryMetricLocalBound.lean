/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryMetricGrowth
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPotentialLocalBound

/-! # Local boundedness from the same smooth metric and physical calibration -/

noncomputable section
open Set Metric MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The same literal smooth metric and age-weighted calibration yield local
boundedness across the deleted set. Ordinary spatial cubic tubes supply the
regular two-segment paths. No field bound, Euclidean derivative constant, or
boundary continuity is retained as a hypothesis. -/
theorem exists_metric_regular_potential_bound_of_calibration_and_cubic_tubes
    (g : SmoothRiemannianMetric I M) (α : M) {S : Set V} {C δ R τ W : ℝ}
    (hδ : 0 < δ)
    (tube : ∀ r, 0 < r → r < δ → volume (thickening r S) < ⊤ ∧
      volume.real (thickening r S) ≤ C * r ^ 3)
    {c : V} (hR : 0 < R) (hτ : 0 < τ)
    (inside : closedBall c R ⊆ chartTargetEuclid (I := I) α)
    {f : V → ℝ} (hf : ∀ x ∈ ball c R \ S, DifferentiableAt ℝ f x)
    (calibration : ∀ x ∈ ball c R \ S,
      τ * (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        invGramOnEuclid (I := I) g α i j x *
          fderiv ℝ f x (EuclideanSpace.single i 1) *
          fderiv ℝ f x (EuclideanSpace.single j 1)) ≤ f x - W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ ball c R \ S, ‖f x‖ ≤ B := by
  obtain ⟨A, hA, growth⟩ := exists_coordinate_growth_constant_of_metric_calibration
    g α (isCompact_closedBall c R) inside hτ
  by_cases empty : (ball c R \ S).Nonempty
  · obtain ⟨p, hp⟩ := empty
    exact exists_regular_ball_potential_bound_of_growth_and_cubic_tubes
      (W := W) (volume : Measure V) hδ tube hR hA.le hp hf
      (fun x hx => growth f W x (ball_subset_closedBall hx.1) (calibration x hx))
  · refine ⟨0, le_rfl, ?_⟩
    intro x hx
    exact False.elim (empty ⟨x, hx⟩)

end RicciFlow.VolumeDichotomy.Closing
