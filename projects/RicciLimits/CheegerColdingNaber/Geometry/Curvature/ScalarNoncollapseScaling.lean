/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Curvature.Energy
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Scalar noncollapse under metric rescaling

A scalar-curvature volume lower bound in the actual manifold dimension is
preserved by any positive constant rescaling, with the same constant. This is
one step in passing scalar noncollapse to the CFSZ blowup limits. The relevant
source is Chow et al., *The Ricci Flow: Techniques and Applications, Part IV*,
`MSM206/tex/chapters/chapter28.tex`, theorem `notes_and_commentary:lbl277`
and the preceding rescaling argument.
-/

open MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local instance : MeasurableSpace M := borel M

/-- Scalar noncollapse at every center and radius is preserved by positive
metric scaling, in the actual dimension and with the same constant. -/
theorem scalar_noncollapse_scaleMetric
    (g : SmoothRiemannianMetric I M) (κ : ℝ)
    (hnoncollapse : ∀ p r, 0 < r →
      (∀ x ∈ riemannianBallOf g p r, metricScalarAt g x ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g p r))
    (c : ℝ) (hc : 0 < c) (p : M) {R : ℝ} (hR : 0 < R)
    (hscalar : ∀ x ∈ riemannianBallOf (scaleMetric c hc g) p R,
      metricScalarAt (scaleMetric c hc g) x ≤ (R ^ 2)⁻¹) :
    ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M (scaleMetric c hc g)
        (riemannianBallOf (scaleMetric c hc g) p R) := by
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let r := R / Real.sqrt c
  have hr : 0 < r := div_pos hR hsqrt
  have hrad : Real.sqrt c * r = R := mul_div_cancel₀ R hsqrt.ne'
  have hball : riemannianBallOf (scaleMetric c hc g) p R = riemannianBallOf g p r := by
    rw [← hrad, riemannianBallOf_scaleMetric]
  have hbound : ∀ x ∈ riemannianBallOf g p r, metricScalarAt g x ≤ (r ^ 2)⁻¹ := by
    intro x hx
    have hh := hscalar x (hball.symm ▸ hx)
    rw [metricScalarAt_scaleMetric] at hh
    have hmul := mul_le_mul_of_nonneg_left hh hc.le
    have heq : c * (c⁻¹ * metricScalarAt g x) = metricScalarAt g x := by
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [heq] at hmul
    have hrpow : (r ^ 2)⁻¹ = c * (R ^ 2)⁻¹ := by
      dsimp only [r]
      rw [div_pow, Real.sq_sqrt hc.le, inv_div]
      ring
    rwa [hrpow]
  have hv := hnoncollapse p r hr hbound
  rw [volume_scaleMetric, Measure.smul_apply, smul_eq_mul, hball]
  have hfactor : 0 ≤ (Real.sqrt c) ^ Module.finrank ℝ E := pow_nonneg hsqrt.le _
  have heq : ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) =
      (ENNReal.ofReal (Real.sqrt c)) ^ Module.finrank ℝ E *
        ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) := by
    rw [← ENNReal.ofReal_pow hsqrt.le, ← ENNReal.ofReal_mul hfactor]
    congr 1
    rw [← hrad, mul_pow]
    ring
  rw [heq]
  exact mul_le_mul' le_rfl hv

/-- Scalar noncollapse below a physical radius survives rescaling whenever
the requested rescaled radius maps below that physical radius. -/
theorem scalar_noncollapse_scaleMetric_below_scale
    (g : SmoothRiemannianMetric I M) (κ ρ : ℝ)
    (hnoncollapse : ∀ p r, 0 < r → r ≤ ρ →
      (∀ x ∈ riemannianBallOf g p r, metricScalarAt g x ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M g (riemannianBallOf g p r))
    (c : ℝ) (hc : 0 < c) (p : M) {R : ℝ} (hR : 0 < R)
    (hscale : R / Real.sqrt c ≤ ρ)
    (hscalar : ∀ x ∈ riemannianBallOf (scaleMetric c hc g) p R,
      metricScalarAt (scaleMetric c hc g) x ≤ (R ^ 2)⁻¹) :
    ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M (scaleMetric c hc g)
        (riemannianBallOf (scaleMetric c hc g) p R) := by
  have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  let r := R / Real.sqrt c
  have hr : 0 < r := div_pos hR hsqrt
  have hrad : Real.sqrt c * r = R := mul_div_cancel₀ R hsqrt.ne'
  have hball : riemannianBallOf (scaleMetric c hc g) p R = riemannianBallOf g p r := by
    rw [← hrad, riemannianBallOf_scaleMetric]
  have hbound : ∀ x ∈ riemannianBallOf g p r, metricScalarAt g x ≤ (r ^ 2)⁻¹ := by
    intro x hx
    have hh := hscalar x (hball.symm ▸ hx)
    rw [metricScalarAt_scaleMetric] at hh
    have hmul := mul_le_mul_of_nonneg_left hh hc.le
    have heq : c * (c⁻¹ * metricScalarAt g x) = metricScalarAt g x := by
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [heq] at hmul
    have hrpow : (r ^ 2)⁻¹ = c * (R ^ 2)⁻¹ := by
      dsimp only [r]
      rw [div_pow, Real.sq_sqrt hc.le, inv_div]
      ring
    rwa [hrpow]
  have hv := hnoncollapse p r hr hscale hbound
  rw [volume_scaleMetric, Measure.smul_apply, smul_eq_mul, hball]
  have hfactor : 0 ≤ (Real.sqrt c) ^ Module.finrank ℝ E := pow_nonneg hsqrt.le _
  have heq : ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) =
      (ENNReal.ofReal (Real.sqrt c)) ^ Module.finrank ℝ E *
        ENNReal.ofReal (κ * r ^ Module.finrank ℝ E) := by
    rw [← ENNReal.ofReal_pow hsqrt.le, ← ENNReal.ofReal_mul hfactor]
    congr 1
    rw [← hrad, mul_pow]
    ring
  rw [heq]
  exact mul_le_mul' le_rfl hv
end DifferentialGeometry
