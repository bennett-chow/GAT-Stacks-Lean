/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! # Integrated tensor metric shifts and the sharp trace-square bound -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
namespace DifferentialGeometry.Tensor0SBundle
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type*} [MeasurableSpace X]
/-- Integrability of the norm of an actual tensor shifted by a scalar metric. -/
theorem integrable_normSq0S_sub_smul_metricTensor0S
    (g : SmoothRiemannianMetric I M) (x : M) (μ : Measure X) [IsFiniteMeasure μ]
    (A : X → Tensor0SSpace 2 I x)
    (hA : Integrable (fun y => normSq0S g x 2 (A y)) μ)
    (htr : Integrable (fun y => metricTracePair0SAt g (A y)) μ) (c : ℝ) :
    Integrable (fun y => normSq0S g x 2 (A y - c • metricTensor0S g x)) μ := by
  simp_rw [normSq0S_sub_smul_metricTensor0S]
  exact (hA.sub (htr.const_mul (2 * c))).add (integrable_const _)
/-- The exact integrated metric-shift identity for a probability distribution of tensors. -/
theorem integral_normSq0S_sub_smul_metricTensor0S
    (g : SmoothRiemannianMetric I M) (x : M) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : X → Tensor0SSpace 2 I x)
    (hA : Integrable (fun y => normSq0S g x 2 (A y)) μ)
    (htr : Integrable (fun y => metricTracePair0SAt g (A y)) μ) (c : ℝ) :
    (∫ y, normSq0S g x 2 (A y - c • metricTensor0S g x) ∂μ) =
      (∫ y, normSq0S g x 2 (A y) ∂μ) -
        2 * c*(∫ y, metricTracePair0SAt g (A y) ∂μ) + c ^ 2*(Module.finrank ℝ E : ℝ) := by
  simp_rw [normSq0S_sub_smul_metricTensor0S]
  have hs : Integrable (fun y => normSq0S g x 2 (A y) -
      2 * c*metricTracePair0SAt g (A y)) μ := hA.sub (htr.const_mul (2 * c))
  rw [integral_add hs (integrable_const (c ^ 2*(Module.finrank ℝ E : ℝ))),
    integral_sub hA (htr.const_mul (2 * c)), integral_const_mul]
  simp
/-- An optimal metric shift bounds the square of the mean tensor trace by its
mean squared norm. This needs genuine L1 inputs, without a tensor-valued integral. -/
theorem sq_integral_metricTrace_le_rank_mul_integral_normSq
    (g : SmoothRiemannianMetric I M) (x : M) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : X → Tensor0SSpace 2 I x)
    (hA : Integrable (fun y => normSq0S g x 2 (A y)) μ)
    (htr : Integrable (fun y => metricTracePair0SAt g (A y)) μ)
    (hn : 0 < Module.finrank ℝ E) :
    (∫ y, metricTracePair0SAt g (A y) ∂μ) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * ∫ y, normSq0S g x 2 (A y) ∂μ := by
  let n : ℝ := Module.finrank ℝ E
  let T := ∫ y, metricTracePair0SAt g (A y) ∂μ
  have hnpos : 0 < n := by dsimp only [n]; exact_mod_cast hn
  have he := integral_normSq0S_sub_smul_metricTensor0S g x μ A hA htr (T / n)
  have hp : 0 ≤ ∫ y, normSq0S g x 2 (A y - (T / n) • metricTensor0S g x) ∂μ :=
    integral_nonneg (fun y => normSq0S_nonneg _ _ _ _)
  rw [he] at hp
  have hh := mul_nonneg hnpos.le hp
  have hc : n * (2*(T / n) * T) - n * ((T / n) ^ 2 * n) = T ^ 2 := by
    field_simp [hnpos.ne']
    ring
  change T ^ 2 ≤ n * _
  nlinarith
end DifferentialGeometry.Tensor0SBundle
