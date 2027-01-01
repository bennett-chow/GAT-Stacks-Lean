/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
import RicciFlow.Analysis.Inequalities.Young

/-! # Tunable Young bounds for intrinsic tensor contractions -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor0SBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Young's inequality for arbitrary covariant tensors, including dimension
zero and zero tensors. No symmetry of either tensor is required. -/
theorem two_abs_inner0S_le_young
    (g : SmoothRiemannianMetric I M) (x : M) (k : ℕ)
    (A B : Tensor0SSpace k I x) {β : ℝ} (hβ : 0 < β) :
    2 * |inner0S g x k A B| ≤ β * normSq0S g x k A + normSq0S g x k B / β := by
  have hh := Real.abs_le_young_of_sq_le_mul (normSq0S_nonneg g x k A)
    (normSq0S_nonneg g x k B) (div_pos hβ (by norm_num : (0 : ℝ) < 2))
    (inner0S_sq_le_mul g x k A B)
  calc
    _ ≤ 2 * (β / 2 * normSq0S g x k A + normSq0S g x k B / (4 * (β / 2))) :=
      mul_le_mul_of_nonneg_left hh (by norm_num)
    _ = _ := by ring

/-- Young's inequality for a covariant two-tensor evaluated twice on the
same vector, with the coefficient on the vector's fourth power. -/
theorem two_abs_tensor02_apply_self_le_young
    (g : SmoothRiemannianMetric I M) (x : M) (A : Tensor0SSpace 2 I x)
    (v : TangentSpace I x) {β : ℝ} (hβ : 0 < β) :
    2 * |A (vec2 v v)| ≤ β * (g.inner x v v) ^ 2 + normSq0S g x 2 A / β := by
  obtain ⟨B, hB⟩ := exists_orthonormal_basis g x
  have hq : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  have hA := normSq0S_nonneg g x 2 A
  have hh := abs_apply_le_sqrt_normSq0S g x 2 B hB A (vec2 v v)
  simp only [Fin.prod_univ_two, vec2, ite_self] at hh
  rw [Real.mul_self_sqrt hq] at hh
  have hs : (A (vec2 v v)) ^ 2 ≤ (g.inner x v v) ^ 2 * normSq0S g x 2 A := by
    have hp := sq_le_sq₀ (abs_nonneg (A (vec2 v v)))
      (mul_nonneg (Real.sqrt_nonneg (normSq0S g x 2 A)) hq)
    have hz := hp.mpr hh
    rw [sq_abs, mul_pow, Real.sq_sqrt hA] at hz
    nlinarith only [hz]
  have hy := Real.abs_le_young_of_sq_le_mul (sq_nonneg (g.inner x v v)) hA
    (div_pos hβ (by norm_num : (0 : ℝ) < 2)) hs
  calc
    _ ≤ 2 * (β / 2 * (g.inner x v v) ^ 2 + normSq0S g x 2 A / (4 * (β / 2))) :=
      mul_le_mul_of_nonneg_left hy (by norm_num)
    _ = _ := by ring

end DifferentialGeometry.Tensor0SBundle
