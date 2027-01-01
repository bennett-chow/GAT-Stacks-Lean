/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Curvature.ScalarNoncollapseScaling
import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm

/-!
# Quantitative noncollapse at a selected curvature scale

In dimension four, the actual scalar contraction satisfies `|R| ≤ 16 |Rm|`.
A curvature bound four therefore allows scalar noncollapse at radius one eighth,
giving a unit-ball lower bound `κ / 4096`. The rescaling theorem retains the
actual metric, ball and curvature selection factor four. Source: CFSZ arXiv v2,
Proposition 7, p. 6; this supplies the scale adjustment in the blueprint.
-/

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Integral.Measure Geometry.Curvature Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local instance : MeasurableSpace M := borel M

/-- Scalar noncollapse and curvature at most four on the unit ball give the
explicit lower volume bound `κ / 4096` in dimension four. -/
theorem volume_unit_ball_lower_bound_of_curvature_le_four
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4) (κ : ℝ) (p : M)
    (hnoncollapse : ∀ r, 0 < r →
      (∀ x ∈ riemannianBallOf g p r, metricScalarAt g x ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 4) ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p r))
    (hcurv : ∀ x ∈ riemannianBallOf g p 1,
      Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ 4) :
    ENNReal.ofReal (κ / 4096) ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p 1) := by
  have hsmall : ENNReal.ofReal (κ * (1 / 8 : ℝ) ^ 4) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p (1 / 8)) := by
    apply hnoncollapse (1 / 8) (by norm_num)
    intro x hx
    have hRm := hcurv x (riemannianBallOf_mono g p (by norm_num : (1 / 8 : ℝ) ≤ 1) hx)
    have hscalar := scalar_abs_le_rm g x
    change |metricScalarAt g x| ≤ (Module.finrank ℝ E : ℝ) ^ 2 * _ at hscalar
    rw [hdim] at hscalar
    norm_num at hscalar hRm ⊢
    linarith [le_abs_self (metricScalarAt g x)]
  have hmono := (riemannianVolumeMeasure I M g).mono
    (riemannianBallOf_mono g p (by norm_num : (1 / 8 : ℝ) ≤ 1))
  convert hsmall.trans hmono using 1
  congr 1
  ring

/-- The factor-four curvature selection bound on `B_(A/sqrt(c))`, with `A ≥ 1`,
gives a positive uniform unit-ball volume bound after scaling by `c`. -/
theorem volume_rescaled_unit_ball_lower_bound_of_curvature_selection
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4) (κ : ℝ)
    (hnoncollapse : ∀ p r, 0 < r →
      (∀ x ∈ riemannianBallOf g p r, metricScalarAt g x ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 4) ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p r))
    (p : M) (c : ℝ) (hc : 0 < c) {A : ℝ} (hA : 1 ≤ A)
    (hcurv : ∀ x ∈ riemannianBallOf g p (A / Real.sqrt c),
      Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ 4 * c) :
    ENNReal.ofReal (κ / 4096) ≤ riemannianVolumeMeasure I M (scaleMetric c hc g)
      (riemannianBallOf (scaleMetric c hc g) p 1) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply volume_unit_ball_lower_bound_of_curvature_le_four (scaleMetric c hc g) hdim κ p
  · intro r hr hscalar
    rw [← hdim]
    apply scalar_noncollapse_scaleMetric g κ ?_ c hc p hr hscalar
    simpa only [hdim] using hnoncollapse
  · intro x hx
    have hsqrt : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have heq : Real.sqrt c * (1 / Real.sqrt c) = 1 := by field_simp
    have hball := riemannianBallOf_scaleMetric c hc g p (1 / Real.sqrt c)
    rw [heq] at hball
    have hmem : x ∈ riemannianBallOf g p (A / Real.sqrt c) :=
      riemannianBallOf_mono g p ((div_le_div_iff_of_pos_right hsqrt).mpr hA) (hball ▸ hx)
    have hRm := hcurv x hmem
    change Real.sqrt (normSq0S (scaleMetric c hc g) x 4 (metricRm04 (scaleMetric c hc g) x)) ≤ 4
    rw [metricRm_norm_scale, metricRm04_apply]
    have hh := mul_le_mul_of_nonneg_left hRm (inv_nonneg.mpr hc.le)
    calc
      c⁻¹ * Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ c⁻¹ * (4 * c) := hh
      _ = 4 := by field_simp
end DifferentialGeometry
