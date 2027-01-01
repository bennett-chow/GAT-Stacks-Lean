/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.LogFisher
import RicciFlow.Analysis.Estimates.LogDensity

/-! Compact-test logarithmic entropy bounds from a one-sided density bound.
The inverse-density contribution cancels against the actual heat measure. -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure
open RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A compact test function requires only an upper bound for log density on its
support. Small density is controlled by cancellation, without a lower bound. -/
theorem PositiveHeatKernel.abs_cutoffLogEntropy_le (K : PositiveHeatKernel g)
    {ψ : M → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {D L t : ℝ} (hD : 0 ≤ D) (hL : 0 ≤ L) (ht : 0 < t) (x : M)
    (hψD : ∀ y, |ψ y| ≤ D)
    (hlog : ∀ y ∈ Function.support ψ, Real.log (K.density t x y) ≤ L) :
    |cutoffLogEntropy g K.density ψ t x| ≤
      (∫ y, |ψ y| ∂riemannianVolumeMeasure I M g) + D * L := by
  let ν := kernelMeasure g K.density t x
  let : IsProbabilityMeasure ν := K.isProbabilityMeasure ht x
  have hρ := (K.spatial_smooth t ht x).continuous
  have hInv : Continuous (fun y => (K.density t x y)⁻¹) :=
    hρ.inv₀ (K.density_ne_zero ht x)
  have hi : Integrable (fun y => |ψ y| * (K.density t x y)⁻¹) ν :=
    (hψ.abs.mul hInv).integrable_of_hasCompactSupport hc.abs.mul_right
  have hdom : Integrable (fun y => |ψ y| * (K.density t x y)⁻¹ + D * L) ν :=
    hi.add (integrable_const _)
  have hp (y : M) : |Real.log (K.density t x y) * ψ y| ≤
      |ψ y| * (K.density t x y)⁻¹ + D * L := by
    by_cases hy : ψ y = 0
    · simp only [hy, mul_zero, abs_zero, zero_mul, zero_add]
      exact mul_nonneg hD hL
    · have hb := mul_le_mul_of_nonneg_left
        (abs_log_le_inv_add_of_log_le (K.positive t ht x y) hL (hlog y hy))
        (abs_nonneg (ψ y))
      calc
        |Real.log (K.density t x y) * ψ y| = |ψ y| * |Real.log (K.density t x y)| := by
          rw [abs_mul, mul_comm]
        _ ≤ |ψ y| * ((K.density t x y)⁻¹ + L) := hb
        _ ≤ |ψ y| * (K.density t x y)⁻¹ + D * L := by
          rw [mul_add]
          exact add_le_add_right (mul_le_mul_of_nonneg_right (hψD y) hL) _
  have he : (∫ y, |ψ y| * (K.density t x y)⁻¹ ∂ν) =
      ∫ y, |ψ y| ∂riemannianVolumeMeasure I M g := by
    rw [K.integral_kernelMeasure ht x]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      dsimp only
      rw [mul_assoc, inv_mul_cancel₀ (K.density_ne_zero ht x y), mul_one])
  calc
    |cutoffLogEntropy g K.density ψ t x| ≤
        ∫ y, (|ψ y| * (K.density t x y)⁻¹ + D * L) ∂ν := by
      simpa only [Real.norm_eq_abs, cutoffLogEntropy] using
        (norm_integral_le_of_norm_le
          (f := fun y => Real.log (K.density t x y) * ψ y) hdom
          (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs] using hp y)))
    _ = (∫ y, |ψ y| ∂riemannianVolumeMeasure I M g) + D * L := by
      rw [integral_add hi (integrable_const _), he, integral_const]
      simp

/-- A polynomial density upper bound yields logarithmic growth for the actual
compact-test entropy. The spatial L1 constant is finite by compact support. -/
theorem PositiveHeatKernel.abs_cutoffLogEntropy_le_of_polynomial_upper
    (K : PositiveHeatKernel g) {ψ : M → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) {D A p t : ℝ} (hD : 0 ≤ D) (hA : 0 < A)
    (hp : 0 ≤ p) (ht : 0 < t) (x : M) (hψD : ∀ y, |ψ y| ≤ D)
    (hub : ∀ y ∈ Function.support ψ, K.density t x y ≤ A * t ^ (-p)) :
    |cutoffLogEntropy g K.density ψ t x| ≤
      ((∫ y, |ψ y| ∂riemannianVolumeMeasure I M g) + D * |Real.log A|) +
        (D * p) * |Real.log t| := by
  have he := K.abs_cutoffLogEntropy_le hψ hc hD
    (add_nonneg (abs_nonneg _) (mul_nonneg hp (abs_nonneg _))) ht x hψD
    (fun y hy => log_le_of_polynomial_upper (K.positive t ht x y) hA hp ht (hub y hy))
  convert he using 1; ring

end CheegerJiangNaber
