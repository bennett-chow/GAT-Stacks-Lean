/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldTestEvolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldGenerator

/-! # A uniform initial-time bound for every physical orbifold cutoff -/
noncomputable section
open Set Manifold Bamler BryantBlueprint Filter MeasureTheory
open scoped NNReal ENNReal
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
    {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

theorem CylindricalModel.exists_initial_test_time_bound (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (φ : SmoothFunction A) (hK : HasCompactSupport (φ : X → ℝ)) (hn : ∀ x, 0 ≤ φ x) :
    ∃ C : ℝ≥0, ∀ (a t : Iio (0 : ℝ)), a < t → ∀ x,
      |kernelEvolutionIn e a φ t x - φ x| ≤ (C : ℝ) * ((t : ℝ) - a) := by
  obtain ⟨C, hC⟩ := exists_abs_driftedHeatOperator_le g f φ hK
  obtain ⟨B, hB⟩ := (hK.isCompact_range φ.continuous).bddAbove
  exact ⟨C, fun a t hat x => H.abs_test_sub_initial_le he φ
    (fun y => ⟨hn y, hB (mem_range_self y)⟩) C hC a t hat x⟩

end BryantOrbifold
