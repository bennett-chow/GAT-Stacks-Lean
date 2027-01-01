/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.PlaneComposition
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-!
# Full metric gradients of two-coordinate compositions

The actual gradient is identified by metric duality and the manifold
chain rule. A quadratic bound controls its whole energy using both
coordinate gradient energies. Pointwise identities require only the
stated differentiability at the evaluation point.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- The actual metric gradient obeys the two-coordinate chain rule. -/
theorem gradientFun_plane_comp
    (g : SmoothRiemannianMetric I M) {F : ℝ × ℝ → ℝ} {X Y : M → ℝ} {x : M}
    (hX : MDifferentiableAt I 𝓘(ℝ, ℝ) X x)
    (hY : MDifferentiableAt I 𝓘(ℝ, ℝ) Y x)
    (hF : DifferentiableAt ℝ F (X x, Y x)) :
    gradientFun g (fun y => F (X y, Y y)) x =
      deriv (fun u => F (u, Y x)) (X x) • gradientFun g X x +
        deriv (fun u => F (X x, u)) (Y x) • gradientFun g Y x := by
  apply gradientFun_eq_of_flat
  ext v
  rw [metricFlatEquiv_apply]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, inner_gradientFun]
  exact mvfderiv_plane_comp_apply hX hY hF v
end DifferentialGeometry.Geometry.Operator
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Bounded plane partials control the full metric gradient, not only directional derivatives. -/
theorem metric_energy_gradient_plane_comp_le
    (g : SmoothRiemannianMetric I M) {F : ℝ × ℝ → ℝ} {X Y : M → ℝ} {x : M}
    (hX : MDifferentiableAt I 𝓘(ℝ, ℝ) X x)
    (hY : MDifferentiableAt I 𝓘(ℝ, ℝ) Y x)
    (hF : DifferentiableAt ℝ F (X x, Y x)) {Cx Cy : ℝ}
    (hFx : |deriv (fun u => F (u, Y x)) (X x)| ≤ Cx)
    (hFy : |deriv (fun u => F (X x, u)) (Y x)| ≤ Cy) :
    g.inner x (gradientFun g (fun y => F (X y, Y y)) x)
      (gradientFun g (fun y => F (X y, Y y)) x) ≤
      2 * (Cx ^ 2 * g.inner x (gradientFun g X x) (gradientFun g X x) +
        Cy ^ 2 * g.inner x (gradientFun g Y x) (gradientFun g Y x)) := by
  let u := deriv (fun t => F (t, Y x)) (X x) • gradientFun g X x
  let v := deriv (fun t => F (X x, t)) (Y x) • gradientFun g Y x
  have hn := metric_inner_self_nonneg g x (u - v)
  have hid : g.inner x (u + v) (u + v) + g.inner x (u - v) (u - v) =
      2 * (g.inner x u u + g.inner x v v) := by
    simp only [map_add, add_apply, map_sub, sub_apply]
    ring
  have hsum : g.inner x (u + v) (u + v) ≤
      2 * (g.inner x u u + g.inner x v v) := by linarith
  have hcx : (deriv (fun t => F (t, Y x)) (X x)) ^ 2 ≤ Cx ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hFx)).2 hFx
  have hcy : (deriv (fun t => F (X x, t)) (Y x)) ^ 2 ≤ Cy ^ 2 := by
    simpa only [sq_abs] using
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hFy)).2 hFy
  have hx := mul_le_mul_of_nonneg_right hcx (metric_inner_self_nonneg g x (gradientFun g X x))
  have hy := mul_le_mul_of_nonneg_right hcy (metric_inner_self_nonneg g x (gradientFun g Y x))
  rw [gradientFun_plane_comp g hX hY hF]
  change g.inner x (u + v) (u + v) ≤ _
  apply hsum.trans
  dsimp only [u, v]
  rw [g.metric_inner_smul_self, g.metric_inner_smul_self]
  exact mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num : (0 : ℝ) ≤ 2)
end DifferentialGeometry.Geometry.Operator
