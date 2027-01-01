/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift

/-! # Sharp trace control by the tensor norm -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The trace-square estimate follows by subtracting the scalar metric part.
The tensor need not be symmetric. -/
theorem metric_trace_sq_le_dimension_mul_norm
    (g : SmoothRiemannianMetric I M) (x : M)
    (hn : 0 < Module.finrank ℝ E) (A : Tensor0SSpace 2 I x) :
    (metricTracePair0SAt g A) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * normSq0S g x 2 A := by
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have h := normSq0S_nonneg g x 2
    (A - (metricTracePair0SAt g A / (Module.finrank ℝ E : ℝ)) • metricTensor0S g x)
  rw [normSq0S_sub_smul_metricTensor0S] at h
  have hm := mul_nonneg hn'.le h
  field_simp at hm
  nlinarith only [hm]

/-- A trace lower bound and a nonnegative trace give the corresponding
negative-square upper bound for the tensor evolution source. -/
theorem negative_norm_le_negative_trace_square
    (g : SmoothRiemannianMetric I M) (x : M)
    (hn : 0 < Module.finrank ℝ E) (A : Tensor0SSpace 2 I x)
    {z : ℝ} (hz : 0 ≤ z) (htrace : z ≤ metricTracePair0SAt g A) :
    -2 * normSq0S g x 2 A ≤ -2 * z ^ 2 / (Module.finrank ℝ E : ℝ) := by
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hs := metric_trace_sq_le_dimension_mul_norm g x hn A
  have hzsq : z ^ 2 ≤ (metricTracePair0SAt g A) ^ 2 :=
    pow_le_pow_left₀ hz htrace 2
  apply (le_div_iff₀ hn').mpr
  nlinarith only [hs, hzsq]

end RicciFlow.Analysis.Parabolic
