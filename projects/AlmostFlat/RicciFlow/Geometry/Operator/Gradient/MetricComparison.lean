/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Dual metric comparison for the actual scalar gradient -/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A pointwise quadratic comparison reverses on the actual gradient energy.
No ambient tangent norm or auxiliary matrix inverse is used. -/
theorem normGradSqFun_le_mul_of_metric_le
    (g h : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hmetric : ∀ v : TangentSpace I x, h.inner x v v ≤ Q * g.inner x v v) :
    normGradSqFun g f x ≤ Q * normGradSqFun h f x := by
  have hg : 0 ≤ normGradSqFun g f x := normGradSqFun_nonneg g f x
  have hh : 0 ≤ normGradSqFun h f x := normGradSqFun_nonneg h f x
  have heq : h.inner x (gradFun h f x) (gradFun g f x) = normGradSqFun g f x := by
    rw [inner_gradFun]
    exact (inner_gradFun g f x (gradFun g f x)).symm
  have hcs := h.metric_inner_cauchy_schwarz_sq x (gradFun h f x) (gradFun g f x)
  rw [heq] at hcs
  have hbound : normGradSqFun g f x ^ 2 ≤
      normGradSqFun h f x * (Q * normGradSqFun g f x) :=
    hcs.trans (mul_le_mul_of_nonneg_left (hmetric (gradFun g f x)) hh)
  by_cases hzero : normGradSqFun g f x = 0
  · rw [hzero]
    positivity
  · have hpos : 0 < normGradSqFun g f x := lt_of_le_of_ne hg (Ne.symm hzero)
    nlinarith

end DifferentialGeometry.Geometry.Operator
