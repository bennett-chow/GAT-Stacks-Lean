/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.NegativeMoments
import RicciFlow.CheegerNaber2015.RegularityScale.CurvatureIntegral
import RicciFlow.CheegerNaber2015.HarmonicRadius.ScaleLaws

/-!
# From geometric tube bounds to (7.7) and (7.8)

For each 0 < q < p, a tubular-volume estimate at exponent 2p bounds the
negative moment of order 2q, with its ordinary geometric volume factor.
-/

noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Integral.Measure HarmonicRadius
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem lintegral_inv_radius_le_of_tube_volume (g : SmoothRiemannianMetric (𝓡 n) M)
    {ρ : M → ℝ≥0∞} (hρ : Measurable ρ) (U : Set M)
    {p q : ℝ} (hq : 0 < q) (hqp : q < p) (A : ℝ≥0∞)
    (hT : ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g
      (riemannianTube g r (U ∩ {x | ρ x ≤ ENNReal.ofReal r})) ≤
        A * ENNReal.ofReal (r ^ (2 * p))) :
    ∫⁻ x in U, (ρ x) ^ (-(2*q)) ∂riemannianVolumeMeasure (𝓡 n) M g ≤
      riemannianVolumeMeasure (𝓡 n) M g U + A * ENNReal.ofReal (q / (p - q)) := by
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  have hsub (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      μ.restrict U {x | ρ x ≤ ENNReal.ofReal r} ≤ A * ENNReal.ofReal (r ^ (2 * p)) := by
    rw [Measure.restrict_apply (measurableSet_le hρ measurable_const), inter_comm]
    apply (measure_mono ?_).trans (hT r hr hr1)
    intro x hx
    refine ⟨x, hx, ?_⟩
    change riemannianEDistOf g x x < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  simpa only [Measure.restrict_apply_univ] using
    RegularityScale.lintegral_negative_rpow_le_of_sublevel (μ.restrict U) hρ hq hqp A hsub

/-- Equation (7.7) from (7.11) with a stronger decay exponent. In the flat
model the integrand is zero since the harmonic radius is infinite. -/
theorem harmonicRadius_negative_moment_of_tube (g : SmoothRiemannianMetric (𝓡 n) M)
    (U : Set M) {p q : ℝ} (hq : 0 < q) (hqp : q < p) (A : ℝ≥0∞)
    (hT : ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g
      (riemannianTube g r (U ∩ {x | harmonicRadius g x ≤ ENNReal.ofReal r})) ≤
        A * ENNReal.ofReal (r ^ (2 * p))) :
    ∫⁻ x in U, (harmonicRadius g x) ^ (-(2*q)) ∂riemannianVolumeMeasure (𝓡 n) M g ≤
      riemannianVolumeMeasure (𝓡 n) M g U + A * ENNReal.ofReal (q / (p - q)) :=
  lintegral_inv_radius_le_of_tube_volume g (lowerSemicontinuous_harmonicRadius g).measurable
    U hq hqp A hT

/-- Equation (7.8) from the tubular estimate for the curvature scale. -/
theorem regularityScale_negative_moment_of_tube (g : SmoothRiemannianMetric (𝓡 n) M)
    (U : Set M) {p q : ℝ} (hq : 0 < q) (hqp : q < p) (A : ℝ≥0∞)
    (hT : ∀ r : ℝ, 0 < r → r ≤ 1 → riemannianVolumeMeasure (𝓡 n) M g
      (riemannianTube g r (U ∩ {x | regularityScale g x ≤ r})) ≤
        A * ENNReal.ofReal (r ^ (2 * p))) :
    ∫⁻ x in U, (ENNReal.ofReal (regularityScale g x)) ^ (-(2*q))
        ∂riemannianVolumeMeasure (𝓡 n) M g ≤
      riemannianVolumeMeasure (𝓡 n) M g U + A * ENNReal.ofReal (q / (p - q)) := by
  apply lintegral_inv_radius_le_of_tube_volume g
    (continuous_regularityScale g).measurable.ennreal_ofReal U hq hqp A
  intro r hr hr1
  simpa only [ENNReal.ofReal_le_ofReal_iff hr.le] using hT r hr hr1

end DifferentialGeometry
