/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
import DifferentialGeometry.Geometry.Operator.DirectionalDerivative
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Native model functions and the canonical manifold chart pullback

The canonical Euclidean pullback can be applied to native model functions through
the actual continuous linear equivalence. These identities retain the support,
smoothness, uniform limit, and coordinate derivatives of that same function.
No isometry assumption on the equivalence is needed.
-/

set_option autoImplicit false
noncomputable section
open Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

omit [I.Boundaryless] in
/-- The canonical pullback recovers a function supported in the chart from its
zero-extended native coordinate expression. -/
theorem chartPullback_chartPullZero (α : M) {f : M → ℝ}
    (hs : tsupport f ⊆ (chartAt H α).source) :
    chartPullback I α (chartPullZero (I := I) α f ∘ (toEuclidean (E := E)).symm) = f := by
  funext x
  by_cases hx : x ∈ (chartAt H α).source
  · rw [chartPullback_apply_of_mem α _ hx, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    have hxs : x ∈ (extChartAt I α).source := by simpa only [extChartAt_source] using hx
    rw [chartPullZero_mem α f ((extChartAt I α).map_source hxs), scalarOnE_extChartAt α f hxs]
  · rw [chartPullback_apply_of_notMem α _ hx]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))).symm

omit [I.Boundaryless] in
/-- The support of a native-model pullback stays in the inverse image of its
original compact coordinate support. -/
theorem tsupport_chartPullback_model_subset [T2Space M]
    (α : M) {v : E → ℝ} (hc : HasCompactSupport v)
    (hs : tsupport v ⊆ (extChartAt I α).target) :
    tsupport (chartPullback I α (v ∘ (toEuclidean (E := E)).symm)) ⊆
      (extChartAt I α).symm '' tsupport v := by
  let e := toEuclidean (E := E)
  have hc' : HasCompactSupport (v ∘ e.symm) := hc.comp_homeomorph e.symm.toHomeomorph
  have hs' : tsupport (v ∘ e.symm) ⊆ chartTargetEuclid (I := I) α := by
    intro y hy
    rw [chartTargetEuclid_eq_preimage_symm]
    exact hs ((tsupport_comp_subset_preimage v e.symm.continuous) hy)
  apply (tsupport_chartPullback_subset α hc' hs').trans
  apply image_mono
  rintro x ⟨y, hy, rfl⟩
  exact (tsupport_comp_subset_preimage v e.symm.continuous) hy

omit [I.Boundaryless] in
/-- Smoothness of the canonical pullback of a compactly supported native model
function follows through the actual continuous linear equivalence. -/
theorem contMDiff_chartPullback_model [T2Space M] [IsManifold I ∞ M]
    (α : M) {v : E → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ (extChartAt I α).target) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (chartPullback I α (v ∘ (toEuclidean (E := E)).symm)) := by
  apply chartPullback_contMDiff α (hv.comp (toEuclidean (E := E)).symm.contDiff)
    (hc.comp_homeomorph (toEuclidean (E := E)).symm.toHomeomorph)
  intro y hy
  rw [chartTargetEuclid_eq_preimage_symm]
  exact hs ((tsupport_comp_subset_preimage v (toEuclidean (E := E)).symm.continuous) hy)

/-- On the open chart target the native expression of its pullback agrees
locally with the original function, including for functions not differentiable
at the chosen point. -/
theorem scalarOnE_chartPullback_model_eventuallyEq
    (α : M) (v : E → ℝ) {y : E} (hy : y ∈ (extChartAt I α).target) :
    scalarOnE (I := I) α
      (chartPullback I α (v ∘ (toEuclidean (E := E)).symm)) =ᶠ[𝓝 y] v := by
  filter_upwards [(isOpen_extChartAt_target (I := I) α).mem_nhds hy] with z hz
  have hx : (extChartAt I α).symm z ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hz
  rw [scalarOnE_def, chartPullback_apply_of_mem α _ hx, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply, (extChartAt I α).right_inv hz]

/-- The actual coordinate derivative of the native-model pullback is the
actual derivative of the same model function. -/
theorem fderiv_scalarOnE_chartPullback_model
    (α : M) (v : E → ℝ) {y : E} (hy : y ∈ (extChartAt I α).target) :
    fderiv ℝ (scalarOnE (I := I) α
      (chartPullback I α (v ∘ (toEuclidean (E := E)).symm))) y = fderiv ℝ v y :=
  (scalarOnE_chartPullback_model_eventuallyEq α v hy).fderiv_eq

/-- Differentiability of the native model function gives manifold
differentiability of its actual pullback at each point of the chart source. -/
theorem mdifferentiableAt_chartPullback_model [IsManifold I 1 M]
    (α : M) {v : E → ℝ} {x : M} (hx : x ∈ (chartAt H α).source)
    (hv : DifferentiableAt ℝ v (extChartAt I α x)) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (chartPullback I α (v ∘ (toEuclidean (E := E)).symm)) x := by
  rw [mdifferentiableAt_iff_source_of_mem_source hx,
    mdifferentiableWithinAt_iff_differentiableWithinAt,
    I.range_eq_univ, differentiableWithinAt_univ]
  apply hv.congr_of_eventuallyEq
  apply scalarOnE_chartPullback_model_eventuallyEq
  exact (extChartAt I α).map_source (by simpa only [extChartAt_source] using hx)

omit [I.Boundaryless] in
/-- Uniform convergence is preserved by the canonical chart pullback and zero
extension, without any regularity or support assumptions on the functions. -/
theorem tendstoUniformly_chartPullback_model
    {ι : Type*} {l : Filter ι} (α : M) {v : ι → E → ℝ} {u : E → ℝ}
    (hv : TendstoUniformly v u l) :
    TendstoUniformly
      (fun j => chartPullback I α (v j ∘ (toEuclidean (E := E)).symm))
      (chartPullback I α (u ∘ (toEuclidean (E := E)).symm)) l := by
  rw [Metric.tendstoUniformly_iff] at hv ⊢
  intro ε hε
  filter_upwards [hv ε hε] with j hj x
  by_cases hx : x ∈ (chartAt H α).source
  · simpa only [chartPullback_apply_of_mem α _ hx, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply] using hj (extChartAt I α x)
  · simpa only [chartPullback_apply_of_notMem α _ hx, dist_self] using hε

end RicciFlow.Analysis.Manifold
