/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Moser.MomentGain
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
/-!
# Scalar Sobolev power estimates imply a pointwise bound

A positive smooth scalar function with quartic bounds for the actual metric
gradients of all its half-powers satisfies the moment gain needed for Moser
iteration. The measure is any finite Borel measure positive on nonempty open
sets; it need not be the metric volume or a probability measure.

The scalar Sobolev and power-gradient estimates remain explicit analytic
inputs. Actual geometric weighted estimates supply them in the form-system
consumers. No pointwise estimate is assumed.
-/
noncomputable section
open MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Analysis.Moser
open Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

private def positivePower (r : C^∞⟮I, M; ℝ⟯) (hr : ∀ x, 0 < r x) (m : ℝ) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => r x ^ m, fun x =>
    (Real.contDiffAt_rpow_const_of_ne (p := m) (hr x).ne').comp_contMDiffAt
      r.contMDiff.contMDiffAt⟩

/-- Scalar Sobolev and actual power-gradient bounds imply an explicit pointwise bound. -/
theorem sqrt_le_of_power_gradient_bound
    (g : SmoothRiemannianMetric I M) (r : C^∞⟮I, M; ℝ⟯) (hr : ∀ x, 0 < r x)
    {μ : Measure M} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {S A κ : ℝ} (hS : 0 ≤ S) (hκ : 1 < κ)
    (hsob : ∀ f : C^∞⟮I, M; ℝ⟯,
      (∫ x, ‖f x‖ ^ (2 * κ) ∂μ) ^ κ⁻¹ ≤
      S * ((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ x, normGradSqFun g f x ∂μ))
    (hgrad : ∀ m : ℝ, 1 ≤ m →
      (∫ x, normGradSqFun g (fun y => r y ^ (m / 2)) x ∂μ) ≤
        A * m ^ 4 * (∫ x, r x ^ m ∂μ)) :
    let C := max 1 (S * (1 + A))
    ∀ x, Real.sqrt (r x) ≤ Real.exp (Real.log C / (2 * (1 - κ⁻¹)) +
      2 * Real.log κ * (κ⁻¹ / (1 - κ⁻¹) ^ 2)) * Real.sqrt (∫ y, r y ∂μ) := by
  intro C
  have gain (m : ℝ) (hm : 1 ≤ m) :
      (∫ x, r x ^ (m * κ) ∂μ) ^ κ⁻¹ ≤
        C * m ^ 4 * (∫ x, r x ^ m ∂μ) := by
    let f := positivePower r hr (m / 2)
    have hf0 (x : M) : 0 < f x := Real.rpow_pos_of_pos (hr x) _
    have he1 : (∫ x, ‖f x‖ ^ (2 * κ) ∂μ) = ∫ x, r x ^ (m * κ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_pos (hf0 x)]
      change (r x ^ (m / 2)) ^ (2 * κ) = _
      rw [← Real.rpow_mul (hr x).le]
      congr 1
      ring
    have he2 : (∫ x, ‖f x‖ ^ 2 ∂μ) = ∫ x, r x ^ m ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_pos (hf0 x)]
      change (r x ^ (m / 2)) ^ (2 : ℕ) = _
      rw [← Real.rpow_two, ← Real.rpow_mul (hr x).le]
      congr 1
      ring
    have he := hgrad m hm
    have hs := hsob f
    rw [he1, he2] at hs
    have hI : 0 ≤ ∫ x, r x ^ m ∂μ := integral_nonneg fun x => Real.rpow_nonneg (hr x).le _
    have hm2 : 1 ≤ m ^ 2 := by nlinarith
    have hm4 : 1 ≤ m ^ 4 := by nlinarith [sq_nonneg (m ^ 2 - 1)]
    have hI' := mul_le_mul_of_nonneg_right hm4 hI
    have hh := mul_le_mul_of_nonneg_left he hS
    change S * (∫ x, normGradSqFun g f x ∂μ) ≤ _ at hh
    have hh' := mul_le_mul_of_nonneg_left hI' hS
    have hC := mul_le_mul_of_nonneg_right (le_max_right 1 (S * (1 + A)))
      (mul_nonneg (pow_nonneg (by linarith : 0 ≤ m) 4) hI)
    change (S * (1 + A)) * (m ^ 4 * (∫ x, r x ^ m ∂μ)) ≤ C * _ at hC
    nlinarith
  let f := fun x => Real.sqrt (r x)
  have hf : Continuous f := r.contMDiff.continuous.sqrt
  have hf0 (x : M) : 0 ≤ f x := Real.sqrt_nonneg _
  have hp (x : M) (z : ℝ) : f x ^ (2 * z) = r x ^ z := by
    dsimp only [f]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hr x).le]
    congr 1
    ring
  have hi (k : ℕ) : Integrable (fun x => f x ^ (2 * κ ^ k)) μ := by
    have hc : Continuous (fun x => f x ^ (2 * κ ^ k)) :=
      (positivePower r hr (κ ^ k)).contMDiff.continuous.congr fun x => (hp x _).symm
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg (k : ℕ) : (∫ x, f x ^ (2 * κ ^ (k + 1)) ∂μ) ^ (1 / κ) ≤
      (C * κ ^ (4 * k)) * (∫ x, f x ^ (2 * κ ^ k) ∂μ) := by
    simp only [hp, one_div]
    have h := gain (κ ^ k) (one_le_pow₀ hκ.le)
    rw [← pow_succ] at h
    simpa only [← pow_mul, Nat.mul_comm, mul_assoc] using h
  have h := continuous_le_of_quartic_moment_gain hf hf0 (le_max_left _ _) hκ hi hg
  have he : (∫ x, f x ^ 2 ∂μ) = ∫ x, r x ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact Real.sq_sqrt (hr x).le
  rw [he] at h
  exact h
end DifferentialGeometry.Analysis.Moser
