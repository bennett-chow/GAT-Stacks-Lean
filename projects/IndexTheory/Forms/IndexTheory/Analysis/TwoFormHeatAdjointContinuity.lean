import IndexTheory.Analysis.TwoFormHeatKernelSmoothness
import IndexTheory.Analysis.TwoFormHeatKernelPairingContinuity
import IndexTheory.Geometry.WhitneyFormOperator
import IndexTheory.Analysis.TwoFormHeatKernelTransfer

/-! # Spatial continuity of the adjoint of heat evaluation -/
noncomputable section
attribute [local instance] DifferentialGeometry.Geometry.Curvature.twoFormFiniteDimensional
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace Bundle

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)

omit [CompactSpace M] [T2Space M] in
private theorem fiber_inner_exterior (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- At a fixed positive time, the adjoint of heat evaluation applied to a smooth
form depends continuously on its evaluation point, in the actual alternating L² norm. -/
private theorem continuous_twoFormHeatEvaluationAdjoint_apply_withWhitney
    (W : Whitney.Data E M) (t : ℝ) (ht : 0 < t) (α : DifferentialForm 𝓘(ℝ, E) M 2) :
    Continuous (fun x => twoFormHeatEvaluationAdjoint g o t ht x (α x)) := by
  let A := fun x => twoFormHeatEvaluationAdjoint g o t ht x (α x)
  have hw (f : (tensorL2AlternatingProjection g 2).range) :
      Continuous (fun x => ⟪A x, f⟫_ℝ) := by
    simp only [A, twoFormHeatEvaluationAdjoint_inner, twoFormHeatEvaluation_apply,
      fiber_inner_exterior]
    exact continuous_const.mul (contMDiff_metricExteriorInnerAt g α
      (smoothTwoFormHeatSemigroup g o t ht f)).continuous
  have hn : Continuous (fun x => ‖A x‖ ^ 2) := by
    have hK := (continuous_transfer_twoFormHeatKernel g o W (t + t) (by positivity)).comp
      (continuous_id.prodMk continuous_id : Continuous (fun x : M => (x, x)))
    have hc := (continuous_const : Continuous (fun _ : M => (2 : ℝ))).mul ((W.continuous_formCovec g 2 α).clm_apply
      (hK.clm_apply (W.continuous_formVec 2 α)))
    apply hc.congr
    intro x
    change 2 * W.formCovec g 2 α x
      (W.transfer 2 (twoFormHeatKernel g o (t+t) (by positivity)) x x
        (W.formVec 2 α x)) = ‖A x‖ ^ 2
    rw [Whitney.Data.formCovec_apply]
    change 2 * metricExteriorInnerAt g x (α x)
      (W.ρ 2 x (W.ι 2 x (twoFormHeatKernel g o (t+t) (by positivity) x x
        (W.ρ 2 x (W.ι 2 x (α x)))))) = _
    erw [W.ρ_ι, W.ρ_ι]
    rw [metricExteriorInnerAt_symm, ← fiber_inner_exterior]
    rw [twoFormHeatKernel_inner]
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
theorem continuous_twoFormHeatEvaluationAdjoint_apply
    (t : ℝ) (ht : 0 < t) (α : DifferentialForm 𝓘(ℝ, E) M 2) :
    Continuous (fun x => twoFormHeatEvaluationAdjoint g o t ht x (α x)) := by
  cases isEmpty_or_nonempty M with
  | inl h =>
    let := h
    apply continuous_iff_continuousAt.mpr
    intro x
    exact isEmptyElim x
  | inr h =>
    let := h
    obtain ⟨W⟩ := Whitney.nonempty_data (E := E) (M := M)
    exact continuous_twoFormHeatEvaluationAdjoint_apply_withWhitney g o W t ht α

end IndexTheory.Analysis

namespace IndexTheory.Analysis
section Whitney
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

/-- Restricting Whitney covectors before adjoint heat evaluation gives a continuous
family of bounded operators into the actual alternating L² space. -/
theorem continuous_twoFormHeatEvaluationAdjoint_whitney
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)
    (W : Whitney.Data E M) (t : ℝ) (ht : 0 < t) :
    Continuous (fun x => (twoFormHeatEvaluationAdjoint g o t ht x).comp (W.ρ 2 x)) := by
  let : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite
  apply continuous_clm_apply.mpr
  intro β
  exact continuous_twoFormHeatEvaluationAdjoint_apply g o t ht (W.constForm 2 β)

end Whitney
end IndexTheory.Analysis
