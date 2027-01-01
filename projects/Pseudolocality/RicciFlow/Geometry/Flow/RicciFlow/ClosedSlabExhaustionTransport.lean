/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ClosedSlabConnectionBound
import RicciFlow.Geometry.Flow.RicciFlow.ClosedSlabMetricBound
import RicciFlow.Geometry.Operator.HessianConnectionComparison

/-! # Transport of one smooth function across the entire closed slab -/
set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Bounded curvature and covariant Ricci derivative transport the actual gradient,
two-sided Hessian and Laplacian bounds of the same function on the full closed slab. -/
theorem IsRicciFlowOn.uniform_smooth_function_bounds_on_closed_slab
    {g : ℝ → SmoothRiemannianMetric I M} {a b B R C : ℝ}
    (hg : IsRicciFlowOn g (Icc a b)) (hab : a < b) (hR : 0 ≤ R)
    (hRm : ∀ t ∈ Icc a b, ∀ x : M, normSq0S (g t) x 4 (metricRm04At (g t) x) ≤ B)
    (hNR : ∀ t ∈ Icc a b, ∀ x : M,
      Real.sqrt (normSq0S (g t) x 3 (metricNablaRic (g t) x)) ≤ R)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hC : 0 ≤ C)
    (hgrad : ∀ x, Real.sqrt ((g a).inner x (gradientFun (g a) ρ x)
      (gradientFun (g a) ρ x)) ≤ C)
    (hhess : ∀ x (v : TangentSpace I x), |hessFun (g a) ρ x v v| ≤ C * (g a).inner x v v) :
    ∃ G H : ℝ, 0 ≤ G ∧ 0 ≤ H ∧ ∀ t ∈ Icc a b, ∀ x : M,
      (g t).inner x (gradientFun (g t) ρ x) (gradientFun (g t) ρ x) ≤ G ∧
      (∀ v : TangentSpace I x, |hessFun (g t) ρ x v v| ≤ H * (g t).inner x v v) ∧
      |laplacian (LeviCivita (g t)) (g t) ρ x| ≤ (Module.finrank ℝ E : ℝ) * H := by
  obtain ⟨c, hc, hm⟩ := hg.metric_comparison_on_closed_slab hab.le hRm
  let A := 3 * R * Real.exp (3 * c) * (b - a)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hconn := hg.connection_difference_bound_on_closed_slab hab hR hNR
    (fun t ht x v => (hm t ht x v).2)
  have hconn' (t : ℝ) (ht : t ∈ Icc a b) (x : M) (v : TangentSpace I x) :
      Real.sqrt ((g a).inner x
        (CovariantDerivative.difference (LeviCivita (g t)) (LeviCivita (g a)) x v v)
        (CovariantDerivative.difference (LeviCivita (g t)) (LeviCivita (g a)) x v v)) ≤
        A * (g a).inner x v v := by
    have hh := hconn t ht x v v
    change _ ≤ A * Real.sqrt ((g a).inner x v v) * Real.sqrt ((g a).inner x v v) at hh
    rwa [mul_assoc, Real.mul_self_sqrt (metric_inner_self_nonneg (g a) x v)] at hh
  let H := (C + C * A) * Real.exp (2 * c)
  refine ⟨Real.exp (2 * c) * C ^ 2, H, by positivity, by dsimp only [H]; positivity, ?_⟩
  intro t ht x
  have hess : ∀ v : TangentSpace I x,
      |hessFun (g t) ρ x v v| ≤ H * (g t).inner x v v :=
    abs_hessian_le_of_connection_difference (g a) (g t) hC hC hA
      (fun y v => (hm t ht y v).1.1) hρ hgrad hhess (hconn' t ht) x
  have hgrad₀ : (g a).inner x (gradientFun (g a) ρ x) (gradientFun (g a) ρ x) ≤ C ^ 2 :=
    (Real.sqrt_le_iff).mp (hgrad x) |>.2
  exact ⟨gradient_sq_le_of_metric_lower (g a) (g t) ρ x (Real.exp_pos _).le
    (fun v => (hm t ht x v).1.1) hgrad₀, hess,
    abs_laplacian_le_of_hessian_quadratic_bound (g t) hρ x hess⟩

end RicciFlow.Geometry.Flow
