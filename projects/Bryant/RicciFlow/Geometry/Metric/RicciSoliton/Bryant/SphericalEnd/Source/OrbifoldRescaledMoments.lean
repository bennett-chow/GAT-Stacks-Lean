/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldQuadraticMoment
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldRescaledPhase
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledVariance

/-! # Centered second moments on the rescaled physical transition rows -/
noncomputable section
open Set MeasureTheory Manifold Bamler
open scoped ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold.CylindricalModel
universe u v
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates X F) (hI : Iio (0 : ℝ) ⊆ I)
    (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l] {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}
local notation "R" => F.rescaledPointedPair b p l
variable (S : CylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) d (SmoothOnLifts A)
      (fun _ => driftedHeatOperator g f))
include S he

/-- The actual squared centered height increment has Gaussian second moment
up to an error uniform in the terminal point. -/
theorem rescaled_pointed_potential_variance {E : ℝ} (hE : ∀ y, g.scalar y + g.energy f y = E)
    (hb : (b : ℝ) ≤ 0) {s t : (R).times} (hst : s < t) (q : (R).flow.Slice t) :
    let Δ := (t : ℝ) - s
    let Y := pointedCenteredPotential F e b p l f E (s := s) q
    let ν := (R).flow.kernel s t hst.le q
    Integrable (fun y => (Y y) ^ 2) ν ∧
      (2 * E * Δ - (∫ y, (Y y) ^ 2 ∂ν)) ∈ Icc 0 (8 * Real.sqrt (Δ * E / 2) * (l : ℝ)) := by
  apply rescaled_centered_secondMoment_of_physical F e hI b p l f
    f.continuous.measurable (g.scalar) _
    (fun w v x => (S.potential_mean_and_variance he hE w v x).2.2)
    (S.norm_gaussian_height_increment_le he hE) hb hst q
  intro x
  refine ⟨S.scalar_nonneg x,?_⟩
  rw [← hE x]
  exact le_add_of_nonneg_right (metric_inner_self_nonneg (g.lift x) _ _)

end BryantOrbifold.CylindricalModel
