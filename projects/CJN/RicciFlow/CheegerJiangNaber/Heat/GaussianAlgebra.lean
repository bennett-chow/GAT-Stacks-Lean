/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.Definitions
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact Gaussian normalization and the elementary entropy-density bound.
The pointwise heat estimates remain hypotheses; no kernel existence or Gaussian
estimate is asserted by these algebraic reductions. -/

noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

/-- Recover the actual density from its normalized logarithm. -/
theorem PositiveHeatKernel.density_eq_gaussian_normalization (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    K.density t x y = (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      Real.exp (-heatLogDensity n K.density t x y) := by
  rw [Real.rpow_def_of_pos (by positivity : 0 < 4 * Real.pi * t), ← Real.exp_add]
  have he : Real.log (4 * Real.pi * t) * (-(n : ℝ) / 2) +
      -heatLogDensity n K.density t x y = Real.log (K.density t x y) := by
    unfold heatLogDensity
    ring
  rw [he, Real.exp_log (K.positive t ht x y)]

/-- A lower logarithmic Gaussian estimate gives the actual density upper bound. -/
theorem PositiveHeatKernel.density_le_of_log_lower (K : PositiveHeatKernel g)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) {C A : ℝ}
    (hlog : -C + A ≤ heatLogDensity n K.density t x y) :
    K.density t x y ≤
      (4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) *
        Real.exp C * Real.exp (-A) := by
  rw [K.density_eq_gaussian_normalization n ht x y,
    Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht.le]
  have he : Real.exp (-heatLogDensity n K.density t x y) ≤ Real.exp C * Real.exp (-A) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hh := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2))
  simpa only [mul_assoc] using hh

omit [T2Space M] [SigmaCompactSpace M] in
/-- Bounds for f, tΔf and t|∇f|² control the actual entropy density by 4B+n. -/
theorem pointedEntropyDensity_abs_le_of_bounds (g : SmoothRiemannianMetric I M)
    (n : ℕ) (ρ : ℝ → M → M → ℝ) {t : ℝ} (ht : 0 < t) (x y : M) {B : ℝ}
    (hf : |heatLogDensity n ρ t x y| ≤ B)
    (hΔ : |t * laplacian (LeviCivita g) g (heatLogDensity n ρ t x) y| ≤ B)
    (hG : t * normGradSqFun g (heatLogDensity n ρ t x) y ≤ B) :
    |pointedEntropyDensity g n ρ t x y| ≤ 4 * B + n := by
  have hG0 : 0 ≤ t * normGradSqFun g (heatLogDensity n ρ t x) y :=
    mul_nonneg ht.le (metric_inner_self_nonneg g y _)
  obtain ⟨hf₀, hf₁⟩ := abs_le.mp hf
  obtain ⟨hΔ₀, hΔ₁⟩ := abs_le.mp hΔ
  apply abs_le.mpr
  unfold pointedEntropyDensity weightedLaplacian
  dsimp only
  change t * g.inner y (gradFun g (heatLogDensity n ρ t x) y)
    (gradFun g (heatLogDensity n ρ t x) y) ≤ B at hG
  change 0 ≤ t * g.inner y (gradFun g (heatLogDensity n ρ t x) y)
    (gradFun g (heatLogDensity n ρ t x) y) at hG0
  constructor <;> nlinarith

end CheegerJiangNaber
