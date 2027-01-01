/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Gradient.Hessian
import RicciFlow.Geometry.Operator.ExponentialInformation
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
/-! # Mixed gradient pairing and its actual Hessian bound

Metric compatibility gives the exact derivative and a dimension-free norm bound.
-/
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
namespace DifferentialGeometry.Geometry.Operator
/-- Exact mixed directional derivative from Levi-Civita metric compatibility. -/
theorem mvfderiv_gradient_inner (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => g.inner y (gradientFun g f y) (gradientFun g h y)) x v =
      hessTensorAt g f x (vec2 v (gradientFun g h x)) +
        hessTensorAt g h x (vec2 v (gradientFun g f x)) := by
  rw [hessTensorAt_apply, hessTensorAt_apply,
    hessFun_eq_cov_grad g hf, hessFun_eq_cov_grad g hh]
  have hd := IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnectionOfMetric_isMetricCompatible g) v
    (gradientFun_mdiffAt g hf x) (gradientFun_mdiffAt g hh x)
  rw [g.symm x (gradientFun g f x)] at hd
  simp_rw [← gradient_eq_gradFun]
  simpa only [LeviCivita_eq_leviCivitaConnectionOfMetric] using hd

/-- The gradient pairing norm is controlled by the two mixed Hessian-gradient products. -/
theorem gradient_inner_norm_le (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) (x : M) :
    let F := fun y => g.inner y (gradientFun g f y) (gradientFun g h y)
    Real.sqrt (g.inner x (gradientFun g F x) (gradientFun g F x)) ≤
      Real.sqrt (normSq0S g x 2 (hessTensorAt g f x)) *
        Real.sqrt (g.inner x (gradientFun g h x) (gradientFun g h x)) +
      Real.sqrt (normSq0S g x 2 (hessTensorAt g h x)) *
        Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) := by
  dsimp only
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  apply gradient_sq_le_of_directional_bound
  intro v
  change |mvfderiv I _ x v| ≤ _
  rw [mvfderiv_gradient_inner g hf hh]
  have hb (u : M → ℝ) (w : TangentSpace I x) :=
    abs_apply_le_norm0S g x 2 (hessTensorAt g u x) (vec2 v w)
  simp only [Fin.prod_univ_two, vec2, show (1 : Fin 2) ≠ 0 by decide,
    ite_true, ite_false] at hb
  calc
    _ ≤ |hessTensorAt g f x (vec2 v (gradientFun g h x))| +
        |hessTensorAt g h x (vec2 v (gradientFun g f x))| := abs_add_le _ _
    _ ≤ _ := (add_le_add (hb f _) (hb h _)).trans_eq (by ring)
omit [T2Space M] in
/-- The pairing of two smooth gradients is smooth. -/
theorem gradient_inner_contMDiff (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) :
    ContMDiff I 𝓘(ℝ) ∞
      (fun y => g.inner y (gradientFun g f y) (gradientFun g h y)) := by
  exact contMDiff_g_inner_of_smooth_sections g (gradG g ⟨f, hf⟩) (gradG g ⟨h, hh⟩)

end DifferentialGeometry.Geometry.Operator
