/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PolynomialMoments

/-! # Polynomial moment bounds with an explicit amplitude scale

Normalizing an observable keeps the actual metric and kernel fixed. This
allows scale-correct moment estimates without constructing a rescaled flow.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A weighted higher moment controls lower moments with any prescribed
positive amplitude scale, under the same actual kernel measures. -/
theorem integral_abs_pow_le_of_scaled_weighted_higher_moment
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T L A R : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
    (m n k : ℕ) (hmn : m ≤ n) (hL : T - s ≤ L) (hR : 0 < R)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ k * |u t x| ^ n
      ∂conjugateKernelMeasure g K T p t) ≤ A) :
    (∫ t in s..d, ∫ x, |u t x| ^ m ∂conjugateKernelMeasure g K T p t) ≤
      R ^ m * ((d - s) + L ^ k * ((R ^ n)⁻¹ * A)) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let v := fun t x => u t x / R
  have hv : ContinuousOn (Function.uncurry v) (Icc s d ×ˢ univ) := hu.div_const R
  have hp (j : ℕ) (t : ℝ) (x : M) : |v t x| ^ j = (R ^ j)⁻¹ * |u t x| ^ j := by
    dsimp only [v]
    rw [abs_div, abs_of_pos hR, div_pow, div_eq_mul_inv, mul_comm]
  have hw (t : ℝ) (x : M) : (T - t)⁻¹ ^ k * |v t x| ^ n =
      (R ^ n)⁻¹ * ((T - t)⁻¹ ^ k * |u t x| ^ n) := by rw [hp]; ring
  have hAv : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ k * |v t x| ^ n ∂ν t) ≤
      (R ^ n)⁻¹ * A := by
    simp_rw [hw, integral_const_mul]
    rw [intervalIntegral.integral_const_mul]
    simpa only [ν, integral_const_mul] using
      mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr (pow_nonneg hR.le n))
  have hb := integral_abs_pow_le_of_weighted_higher_moment hK hg has hsd hdT hTb
    p v hv m n k hmn hL hAv
  simp_rw [hp, integral_const_mul] at hb
  rw [intervalIntegral.integral_const_mul] at hb
  have hh := mul_le_mul_of_nonneg_left hb (pow_nonneg hR.le m)
  simpa only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hR.ne'), one_mul] using hh

end RicciFlow.Analysis.Heat.Evolving
