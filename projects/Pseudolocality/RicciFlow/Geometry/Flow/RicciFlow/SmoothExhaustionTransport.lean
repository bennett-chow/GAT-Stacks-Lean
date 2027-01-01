/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Operator.HessianMetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricFirstOrder

/-! # Transport of an actual smooth exhaustion on a complete Ricci-flow slab

The reference smooth function is an explicit input. This file does not construct
a smooth Hessian-controlled exhaustion from complete bounded-curvature geometry.
-/
set_option autoImplicit false
noncomputable section
open Set Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- On a positive-time slab of an actual complete bounded-curvature Ricci flow,
one supplied smooth function with reference gradient and two-sided Hessian bounds
has uniform actual gradient, two-sided Hessian and absolute Laplacian bounds.
No derivative bound on curvature is an additional hypothesis. -/
theorem IsRicciFlowOn.uniform_smooth_function_bounds_on_slab
    {g : ℝ → SmoothRiemannianMetric I M} {a σ b T B C : ℝ}
    (hg : IsRicciFlowOn g (Icc a T)) (haσ : a < σ) (hσb : σ < b) (hbT : b < T)
    (hc : RiemannianMetricComplete (g a)) (hB : 0 ≤ B)
    (hRm : ∀ t ∈ Icc a T, ∀ x : M, normSq0S (g t) x 4 (metricRm04At (g t) x) ≤ B)
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hC : 0 ≤ C)
    (hgrad : ∀ x, (g σ).inner x (gradientFun (g σ) ρ x) (gradientFun (g σ) ρ x) ≤ C)
    (hhess : ∀ x, ∀ v : TangentSpace I x, |hessFun (g σ) ρ x v v| ≤ C * (g σ).inner x v v) :
    ∃ G H : ℝ, 0 ≤ G ∧ 0 ≤ H ∧ ∀ t ∈ Icc σ b, ∀ x : M,
      (g t).inner x (gradientFun (g t) ρ x) (gradientFun (g t) ρ x) ≤ G ∧
      (∀ v : TangentSpace I x, |hessFun (g t) ρ x v v| ≤ H * (g t).inner x v v) ∧
      |laplacian (LeviCivita (g t)) (g t) ρ x| ≤ (Module.finrank ℝ E : ℝ) * H := by
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  let S : SolutionOn (I := I) (M := M)
      (RealTimeInterval.closed a T (haσ.trans (hσb.trans hbT)).le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hg.isSolutionOn (uniqueDiffOn_Icc (haσ.trans (hσb.trans hbT)))
  obtain ⟨Λ, C₁, hΛ, hC₁, hequiv, hjet⟩ :=
    exists_uniform_metric_first_order_bound_on_slab S hS haσ hσb
      (Icc_subset_Icc le_rfl hbT.le)
      (by intro t ht; exact ⟨ht.1, ht.2.trans_lt hbT⟩) hc hB
      (fun t ht => hRm t ⟨ht.1, ht.2.trans hbT.le⟩)
  let H : ℝ := C * Λ + Real.sqrt C * ((3 / 2 : ℝ) * Λ ^ 3 * C₁ * Λ)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  refine ⟨Λ * C, H, mul_nonneg hΛ0 hC, hH, ?_⟩
  intro t ht x
  have hess : ∀ v : TangentSpace I x,
      |hessFun (g t) ρ x v v| ≤ H * (g t).inner x v v :=
    abs_hessian_le_of_metric_first_order (g σ) (g t) hΛ hC hC₁
      (hequiv t ht) (hjet t ht) hρ x (hgrad x) (hhess x)
  exact ⟨gradient_sq_le_of_metric_lower (g σ) (g t) ρ x hΛ0
    (fun v => ((metricUniformEquivalentOn_symm (hequiv t ht)).2 x (mem_univ x) v).2)
    (hgrad x), hess, abs_laplacian_le_of_hessian_quadratic_bound (g t) hρ x hess⟩

end RicciFlow.Geometry.Flow
