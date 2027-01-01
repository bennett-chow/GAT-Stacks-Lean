/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.HarmonicDistanceSharp
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage

/-!
# Diagonal Gram error for harmonic replacements of distance coordinates

A bounded gradient close in mean square to a unit distance gradient has
small squared Gram defect. All integrals are taken over the actual
Riemannian volume.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal ProbabilityTheory

namespace DifferentialGeometry

open Geometry.Operator Geometry.Connection Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Squared length defect at a unit tangent vector is bounded by squared
distance whenever the compared vector has length at most two. -/
theorem sq_metric_norm_error_le_nine_mul (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) (hv : g.inner x v v ≤ 4) (hw : g.inner x w w = 1) :
    (g.inner x v v - 1) ^ 2 ≤ 9 * g.inner x (v - w) (v - w) := by
  let a := Real.sqrt (g.inner x (v - w) (v - w))
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = g.inner x (v - w) (v - w) := Real.sq_sqrt (metric_inner_self_nonneg ..)
  have hv2 : Real.sqrt (g.inner x v v) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith⟩
  have hi : g.inner x v v - 1 = g.inner x (v - w) v + g.inner x (v - w) w := by
    simp only [map_sub, sub_apply, g.symm x w v, hw]
    ring
  have h1 := (g.abs_metric_inner_le_sqrt_metric_quadratic x (v - w) v).trans
    (mul_le_mul_of_nonneg_left hv2 ha)
  have h2 : |g.inner x (v - w) w| ≤ a := by
    simpa only [hw, Real.sqrt_one, mul_one] using g.abs_metric_inner_le_sqrt_metric_quadratic
      x (v - w) w
  have h : |g.inner x v v - 1| ≤ 3 * a := by
    rw [hi]
    exact (abs_add_le _ _).trans (by linarith)
  have hh := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 3 * a)).mpr h
  rw [sq_abs] at hh
  nlinarith only [hh, ha2]

end DifferentialGeometry

namespace MeasureTheory

/-- A deviation estimate on a reference region transfers to the conditional
measure on a smaller ball at the single cost of the relative volume bound. -/
theorem lintegral_cond_le_of_mass_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : Set X} {f : X → ℝ≥0∞} (hA : μ A ≠ 0) (hf : μ A ≠ ⊤)
    {D K : ℝ≥0∞} (hm : μ B ≤ D * μ A)
    (hi : (∫⁻ x in A, f x ∂μ) ≤ K * μ B) :
    (∫⁻ x, f x ∂μ[|A]) ≤ K * D := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  calc
    _ ≤ (μ A)⁻¹ * (K * (D * μ A)) := mul_le_mul' le_rfl (hi.trans (mul_le_mul' le_rfl hm))
    _ = (μ A)⁻¹ * μ A * (K * D) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hA hf, one_mul]

/-- The scaled version allows, in particular, the radius-squared Hessian weight. -/
theorem mul_lintegral_cond_le_of_mass_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {A B : Set X} {f : X → ℝ≥0∞} (hA : μ A ≠ 0) (hf : μ A ≠ ⊤)
    {D K a : ℝ≥0∞} (hm : μ B ≤ D * μ A)
    (hi : a * (∫⁻ x in A, f x ∂μ) ≤ K * μ B) :
    a * (∫⁻ x, f x ∂μ[|A]) ≤ K * D := by
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, mul_left_comm a]
  calc
    _ ≤ (μ A)⁻¹ * (K * (D * μ A)) := mul_le_mul' le_rfl (hi.trans (mul_le_mul' le_rfl hm))
    _ = (μ A)⁻¹ * μ A * (K * D) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hA hf, one_mul]

/-- A normalized real integral bound has the corresponding extended-valued
set-integral interpretation on a possibly different integration region. -/
theorem setLIntegral_ofReal_le_of_setIntegral_le_mass {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A B : Set X} {f : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : μ B ≠ ⊤)
    (hi : IntegrableOn f A μ) (hp : ∀ᵐ x ∂μ.restrict A, 0 ≤ f x)
    (h : (∫ x in A, f x ∂μ) ≤ c * μ.real B) :
    (∫⁻ x in A, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal c * μ B := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp]
  simpa only [ENNReal.ofReal_mul hc, measureReal_def, ENNReal.ofReal_toReal hf] using
    ENNReal.ofReal_le_ofReal h

end MeasureTheory
