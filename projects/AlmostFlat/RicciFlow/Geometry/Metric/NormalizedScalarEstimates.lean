/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SectionalScalarEstimates

/-! # Scalar estimates after actual diameter normalization

The metric is literally scaled by `B⁻²`. Its sectional curvature and distance
are derived from the original metric, and both scalar estimates use the
Riemannian volume of that same scaled metric. At diameter scale one their
constants depend only on the original Euclidean model and exponent.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace DifferentialGeometry.SmoothRiemannianMetric
open Geometry.Riemannian Geometry.Riemannian.NormalCoordinates
  Integral.Measure Geometry.Operator Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private theorem normalized_geometry
    (g : SmoothRiemannianMetric I M) {K B : ℝ} (hB : 0 < B)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K)
    (hdiam : ∀ x y : M, riemannianEDistOf g x y ≤ ENNReal.ofReal B) :
    let g₁ := scaleMetric (B⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hB)) g
    (∀ x y : M, riemannianEDistOf g₁ x y ≤ ENNReal.ofReal 1) ∧
    ∀ x : M, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g₁ x v w| ≤ K * B ^ 2 := by
  constructor
  · intro x y
    rw [edistOf_scale, Real.sqrt_sq (inv_nonneg.mpr hB.le)]
    calc
      _ ≤ ENNReal.ofReal B⁻¹ * ENNReal.ofReal B := by gcongr; exact hdiam x y
      _ = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne']
  · intro x v w hvw
    rw [sectionalCurvature_scaleMetric, inv_pow, inv_inv, abs_mul,
      abs_of_nonneg (sq_nonneg B)]
    exact (mul_le_mul_of_nonneg_left (hsec x v w hvw) (sq_nonneg B)).trans_eq (mul_comm _ _)

private theorem normalized_radius {K B a c : ℝ} (hK : 0 < K) (hB : 0 < B)
    (h : c * B ≤ a / Real.sqrt K) : c ≤ a / Real.sqrt (K * B ^ 2) := by
  rw [Real.sqrt_mul hK.le, Real.sqrt_sq hB.le]
  apply (le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hK) hB)).mpr
  have hh := (le_div_iff₀ (Real.sqrt_pos.mpr hK)).mp h
  nlinarith

/-- Scalar variance for the actual diameter-normalized metric. The constant
contains only the dimension, and the mean uses that metric's own volume. -/
theorem integral_variance_normalized_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) {K B : ℝ} (hK : 0 < K) (hB : 0 < B)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K)
    (hdiam : ∀ x y : M, riemannianEDistOf g x y ≤ ENNReal.ofReal B)
    (hsmall : 6 * B ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let g₁ := scaleMetric (B⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hB)) g
    let μ := riemannianVolumeMeasure I M g₁
    (∫ y, ‖f y - ⨍ z, f z ∂μ‖ ^ 2 ∂μ) ≤
      (16 * (24 : ℝ) ^ Module.finrank ℝ E) * ∫ y, normGradSqFun g₁ f y ∂μ := by
  obtain ⟨hd, hs⟩ := normalized_geometry g hB hsec hdiam
  have hr := normalized_radius hK hB hsmall
  simpa only [mul_one, one_pow] using
    integral_variance_le_of_sectional_bound
      (scaleMetric (B⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hB)) g)
      (mul_pos hK (sq_pos_of_pos hB))
        zero_lt_one hs hd (by simpa only [mul_one] using hr) hf

/-- Normalized scalar Sobolev control after actual diameter normalization.
The model-only constant has unit radius; no original volume enters it. -/
theorem integral_sobolev_normalized_le_of_sectional_bound
    (g : SmoothRiemannianMetric I M) {K B : ℝ} (hK : 0 < K) (hB : 0 < B)
    (hsec : ∀ x : M, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g x v w| ≤ K)
    (hdiam : ∀ x y : M, riemannianEDistOf g x y ≤ ENNReal.ofReal B)
    (hsmall : 10 * B ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    let g₁ := scaleMetric (B⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hB)) g
    let μ := riemannianVolumeMeasure I M g₁
    let μ₁ := (μ univ)⁻¹ • μ
    (∫ y, ‖f y‖ ^ (2 * (p : ℝ)) ∂μ₁) ^ ((p : ℝ)⁻¹) ≤
      modelSobolevEnergyConstant E 1 p *
        ((∫ y, ‖f y‖ ^ 2 ∂μ₁) + ∫ y, normGradSqFun g₁ f y ∂μ₁) := by
  obtain ⟨hd, hs⟩ := normalized_geometry g hB hsec hdiam
  have hr := normalized_radius hK hB hsmall
  exact integral_sobolev_le_of_sectional_bound
    (scaleMetric (B⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hB)) g)
    (mul_pos hK (sq_pos_of_pos hB))
      zero_lt_one hs hd (by simpa only [mul_one] using hr) hp hf

end DifferentialGeometry.SmoothRiemannianMetric
