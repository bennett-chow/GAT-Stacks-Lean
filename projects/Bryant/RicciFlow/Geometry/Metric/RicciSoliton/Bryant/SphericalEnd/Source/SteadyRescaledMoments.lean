/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyQuadraticMoment
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyRescaledPhase
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledVariance

/-! # Centered second moments on the rescaled physical transition rows -/
noncomputable section
open Set MeasureTheory Manifold Bamler
open scoped ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle BryantBlueprint.SphericalEnd
namespace BryantBlueprint.SmoothCylindricalModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates M F) (hI : Iio (0 : ℝ) ⊆ I)
    (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l] {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}
local notation "R" => F.rescaledPointedPair b p l
variable (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation (negativeCoordinates F e hI) d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
include S he

/-- The actual squared centered height increment has Gaussian second moment
up to an error uniform in the terminal point. -/
theorem rescaled_pointed_potential_variance {E : ℝ} (hE : ∀ y, hamiltonEnergy g f y = E)
    (hb : (b : ℝ) ≤ 0) {s t : (R).times} (hst : s < t) (q : (R).flow.Slice t) :
    let Δ := (t : ℝ) - s
    let Y := pointedCenteredPotential F e b p l f E (s := s) q
    let ν := (R).flow.kernel s t hst.le q
    Integrable (fun y => (Y y) ^ 2) ν ∧
      (2 * E * Δ - (∫ y, (Y y) ^ 2 ∂ν)) ∈ Icc 0 (8 * Real.sqrt (Δ * E / 2) * (l : ℝ)) := by
  apply rescaled_centered_secondMoment_of_physical F e hI b p l f
    f.contMDiff.continuous.measurable (metricScalarAt g) _
    (fun w v x => (S.potential_mean_and_variance he hE w v x).2.2)
    (S.norm_gaussian_height_increment_le he hE) hb hst q
  intro x
  refine ⟨S.scalar_nonneg x,?_⟩
  rw [← hE x]
  exact le_add_of_nonneg_right (metric_inner_self_nonneg g x _)

end BryantBlueprint.SmoothCylindricalModel
