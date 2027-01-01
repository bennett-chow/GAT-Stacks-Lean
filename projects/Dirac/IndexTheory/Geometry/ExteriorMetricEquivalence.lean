import IndexTheory.Geometry.MetricEllipticity
import IndexTheory.Geometry.MetricCoefficientDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Produced uniform metric equivalence on the actual exterior -/
set_option autoImplicit false
noncomputable section
open Filter Manifold DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] in
/-- Zeroth-order coefficient decay produces a late radius where the actual
metric is uniformly bounded above and below by the Euclidean metric. -/
theorem exists_late_metric_inner_bounds_of_coefficient_decay
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    {C τ R₀ : ℝ} (hτ : 0 < τ)
    (hdecay : ∀ x : U, R₀ ≤ ‖(x : E)‖ →
      ‖metricCoefficientsOnOpen U g x - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤
        C * ‖(x : E)‖ ^ (-τ)) :
    ∃ R₁ : ℝ, R₀ ≤ R₁ ∧ ∀ x : U, R₁ ≤ ‖(x : E)‖ → ∀ v : E,
      (1/2)*‖v‖^2 ≤ g.inner x v v ∧ g.inner x v v ≤ 2*‖v‖^2 := by
  have hlim : Tendsto (fun R : ℝ => C*R^(-τ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hτ).const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  refine ⟨max R₀ R,le_max_left _ _,fun x hx v => ?_⟩
  have hsmall : ‖metricCoefficientsOnOpen U g x -
      (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤ 1/2 :=
    (hdecay x ((le_max_left _ _).trans hx)).trans
      (hR _ ((le_max_right _ _).trans hx)).le
  exact metric_inner_bounds_of_coefficient_norm_le_half U g x hsmall v

end IndexTheory
