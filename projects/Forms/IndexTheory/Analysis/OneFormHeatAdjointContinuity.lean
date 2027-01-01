import IndexTheory.Analysis.OneFormHeatKernelSmoothness
import IndexTheory.Analysis.OneFormHeatTrace
import IndexTheory.Analysis.OneFormHeatKernelChart
import IndexTheory.Geometry.WhitneyFormOperator


/-! # Spatial continuity of the adjoint of heat evaluation -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace Bundle

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)

/-- At a fixed positive time, the adjoint of heat evaluation applied to a smooth
form depends continuously on its evaluation point, in the actual alternating L² norm. -/
private theorem continuous_oneFormHeatEvaluationAdjoint_apply_withWhitney
    (W : Whitney.Data E M) (t : ℝ) (ht : 0 < t) (α : DifferentialForm 𝓘(ℝ, E) M 1) :
    Continuous (fun x => oneFormHeatEvaluationAdjoint g o t ht x (α x)) := by
  let A := fun x => oneFormHeatEvaluationAdjoint g o t ht x (α x)
  have hw (f : (tensorL2AlternatingProjection g 1).range) :
      Continuous (fun x => ⟪A x, f⟫_ℝ) := by
    simp only [A, oneFormHeatEvaluationAdjoint_inner, oneFormHeatEvaluation_apply,
      oneFormMetricData_inner_eq_metricExteriorInnerAt]
    exact (contMDiff_metricExteriorInnerAt g α
      (smoothOneFormHeatSemigroup g o t ht f)).continuous
  have hn : Continuous (fun x => ‖A x‖ ^ 2) := by
    have hKernel : Continuous (fun p : M × M =>
        W.transfer 1 (oneFormHeatKernel g o (t+t) (by positivity)) p.1 p.2) :=
      W.continuous_transfer 1 _ fun x₀ y₀ =>
        continuousAt_oneFormHeatKernel_tangentChart g o (t+t) (by positivity) x₀ y₀
    have hK := hKernel.comp
      (continuous_id.prodMk continuous_id : Continuous (fun x : M => (x, x)))
    have hc := (W.continuous_formCovec g 1 α).clm_apply
      (hK.clm_apply (W.continuous_formVec 1 α))
    apply hc.congr
    intro x
    change W.formCovec g 1 α x
      (W.transfer 1 (oneFormHeatKernel g o (t+t) (by positivity)) x x
        (W.formVec 1 α x)) = ‖A x‖ ^ 2
    rw [Whitney.Data.formCovec_apply]
    change metricExteriorInnerAt g x (α x)
      (W.ρ 1 x (W.ι 1 x (oneFormHeatKernel g o (t+t) (by positivity) x x
        (W.ρ 1 x (W.ι 1 x (α x)))))) = _
    erw [W.ρ_ι, W.ρ_ι]
    rw [metricExteriorInnerAt_symm, ← oneFormMetricData_inner_eq_metricExteriorInnerAt]
    rw [oneFormHeatKernel_inner]
    have hh : (t+t)/2 = t := by ring
    simp only [hh, A, real_inner_self_eq_norm_sq]
  apply continuous_iff_continuousAt.mpr
  intro p
  change Filter.Tendsto A (𝓝 p) (𝓝 (A p))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hs : Filter.Tendsto (fun x => ‖A x - A p‖ ^ 2) (𝓝 p) (𝓝 0) := by
    have hc := (hn.sub ((continuous_const : Continuous (fun _ : M => (2 : ℝ))).mul (hw (A p)))).add
      (continuous_const : Continuous (fun _ : M => ‖A p‖ ^ 2))
    have hl := hc.tendsto p
    change Filter.Tendsto
      (fun x => ‖A x‖ ^ 2 - 2 * ⟪A x, A p⟫_ℝ + ‖A p‖ ^ 2)
      (𝓝 p) (𝓝 (‖A p‖ ^ 2 - 2 * ⟪A p, A p⟫_ℝ + ‖A p‖ ^ 2)) at hl
    have he : ‖A p‖ ^ 2 - 2 * ⟪A p, A p⟫_ℝ + ‖A p‖ ^ 2 = 0 := by
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [he] at hl
    simpa only [norm_sub_sq_real] using hl
  have hr := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  change Filter.Tendsto (fun x => Real.sqrt (‖A x - A p‖ ^ 2))
    (𝓝 p) (𝓝 (Real.sqrt 0)) at hr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hr

/-- At a fixed positive time the actual adjoint heat evaluation of a smooth form
is continuous in the alternating L² norm. -/
theorem continuous_oneFormHeatEvaluationAdjoint_apply
    (t : ℝ) (ht : 0 < t) (α : DifferentialForm 𝓘(ℝ, E) M 1) :
    Continuous (fun x => oneFormHeatEvaluationAdjoint g o t ht x (α x)) := by
  cases isEmpty_or_nonempty M with
  | inl h =>
    let := h
    apply continuous_iff_continuousAt.mpr
    intro x
    exact isEmptyElim x
  | inr h =>
    let := h
    obtain ⟨W⟩ := Whitney.nonempty_data (E := E) (M := M)
    exact continuous_oneFormHeatEvaluationAdjoint_apply_withWhitney g o W t ht α

end IndexTheory.Analysis

namespace IndexTheory.Analysis
section Whitney
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- Restricting Whitney covectors before adjoint heat evaluation gives a continuous
family of bounded operators into the actual alternating L² space. -/
theorem continuous_oneFormHeatEvaluationAdjoint_whitney
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
    (W : Whitney.Data E M) (t : ℝ) (ht : 0 < t) :
    Continuous (fun x => (oneFormHeatEvaluationAdjoint g o t ht x).comp (W.ρ 1 x)) := by
  let : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite
  apply continuous_clm_apply.mpr
  intro β
  exact continuous_oneFormHeatEvaluationAdjoint_apply g o t ht (W.constForm 1 β)

end Whitney
end IndexTheory.Analysis
