/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedWeightedExpectationLocal
import RicciFlow.Analysis.Heat.Evolving.ConjugateEnergy
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

/-! # Exact signed weighted heat balance on the original closed band

The test need only be smooth on this band. The original metric and supplied
kernel produce both the integrability and the endpoint identity. In particular,
this identity retains the signed part of the regularized Jacobian heat defect.
No absolute heat-defect bound or integrability premise is assumed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact tilted adjoint balance, including the original two endpoint
traces. All spatial and temporal integrability follows from smoothness on
this actual compact band. The initial time can equal the kernel-slab edge. -/
theorem integral_exp_kernelPotential_heat_balance
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (α : ℝ) (ψ : ℝ → M → ℝ)
    (hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Icc s d ×ˢ univ)) :
    let g := S.base.metric
    let f := fun t => kernelPotential g K t T p
    let ν := fun t => conjugateKernelMeasure g K T p t
    let P := fun t x =>
      (derivWithin (fun r => ψ r x) (Icc s d) t - sliceLaplacian g t (ψ t) x +
        α * ψ t x * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) -
          metricScalarAt (g t) x) +
        (α ^ 2 - α) * ψ t x * normGradSqFun (g t) (f t) x) * Real.exp (α * f t x)
    IntervalIntegrable (fun t => ∫ x, P t x ∂ν t) volume s d ∧
      (∫ t in s..d, ∫ x, P t x ∂ν t) =
        (∫ x, ψ d x * Real.exp (α * f d x) ∂ν d) -
          (∫ x, ψ s x * Real.exp (α * f s x) ∂ν s) := by
  let g := S.base.metric
  let f := fun t => kernelPotential g K t T p
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => derivWithin (fun r => ψ r x) (Icc s d) t -
    sliceLaplacian g t (ψ t) x
  let P := fun t x => (R t x +
    α * ψ t x * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) -
      metricScalarAt (g t) x) +
    (α ^ 2 - α) * ψ t x * normGradSqFun (g t) (f t) x) * Real.exp (α * f t x)
  let F := fun t => ∫ x, ψ t x * Real.exp (α * f t x) ∂ν t
  let Q := fun t => ∫ x, P t x ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hbefore : Icc s d ⊆ Ico a T := fun t ht => ⟨has.trans ht.1, ht.2.trans_lt hdT⟩
  have haT : a < T := has.trans_lt (hsd.trans hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono hbefore Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hsd) hmetric hψ).continuousOn
  have hsc := (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hqc : ContinuousOn
      (fun z : ℝ × M => normGradSqFun (g z.1) (f z.1) z.2) (Icc s d ×ˢ univ) := by
    simpa only [normGradSqFun, gradient_eq_gradFun] using
      (contMDiffOn_gradient_energy_of_joint_metric_within_normed g (u := f) hmetric hf).continuousOn
  have hτ : ContinuousOn (fun z : ℝ × M => T - z.1) (Icc s d ×ˢ univ) :=
    continuousOn_const.sub continuousOn_fst
  have hτne : ∀ z ∈ Icc s d ×ˢ (univ : Set M), 2 * (T - z.1) ≠ 0 := by
    intro z hz
    exact mul_ne_zero (by norm_num) (sub_pos.mpr (hz.1.2.trans_lt hdT)).ne'
  have hfrac : ContinuousOn
      (fun z : ℝ × M => (Module.finrank ℝ E : ℝ) / (2 * (T - z.1)))
      (Icc s d ×ˢ univ) := continuousOn_const.div (continuousOn_const.mul hτ) hτne
  have hexp : ContinuousOn
      (fun z : ℝ × M => Real.exp (α * f z.1 z.2)) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul α)
  have hPc : ContinuousOn (Function.uncurry P) (Icc s d ×ˢ univ) :=
    ((hRc.add ((hψ.continuousOn.const_mul α).mul (hfrac.sub hsc))).add
      ((hψ.continuousOn.const_mul (α ^ 2 - α)).mul hqc)).mul hexp
  have hQc : ContinuousOn Q (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime P hPc
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime _
      (hψ.continuousOn.mul hexp)
  have hFd (t : ℝ) (ht : t ∈ Ioo s d) : HasDerivAt F (Q t) t := by
    have hh := integral_exp_kernelPotential_test_hasDerivAt_on S hS hflow hg hK
      has hdT.le ht hTb p α (hψ.mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
    apply hh.congr_deriv
    simp only [Q, P, R, g, f, ν,
      derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hint : IntervalIntegrable Q volume s d := hQc.intervalIntegrable_of_Icc hsd.le
  exact ⟨hint, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsd.le hFc hFd hint⟩

end RicciFlow.Bamler.Entropy
