/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedWeightedExpectation

/-! # Local evolution of exponentially weighted kernel expectations

The actual tilted-density adjoint source is paired with a signed smooth test
on its original open time band. Measure conversion is needed only locally
around the selected time; no extension to the kernel pole is required.
This is the local version of the identity underlying `eq_int_tauR_computation`,
for the weighted Hessian estimates `eq_int_nab2nab_p` and
`eq_nab2yypealphC` in Bamler III, arXiv:2009.03243v2,
`Prop_properties_splitting_map`. All real exponential weights are retained.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact weighted expectation derivative for a test smooth only on its original band. -/
theorem integral_exp_kernelPotential_test_hasDerivAt_on
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hdT : d ≤ T) (ht : t ∈ Ioo s d)
    (hTb : T ≤ b) (p : M) (α : ℝ)
    {ψ : ℝ → M → ℝ}
    (hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Ioo s d ×ˢ univ)) :
    let f := fun r => kernelPotential S.base.metric K r T p
    HasDerivAt (fun r => ∫ x, ψ r x * Real.exp (α * f r x)
      ∂conjugateKernelMeasure S.base.metric K T p r)
      (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x +
        α * ψ t x * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) -
          metricScalarAt (S.base.metric t) x) +
        (α ^ 2 - α) * ψ t x * normGradSqFun (S.base.metric t) (f t) x) *
          Real.exp (α * f t x)
        ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  have hband : Ioo s d ⊆ Ioo a T := fun r hr => ⟨has.trans_lt hr.1, hr.2.trans_le hdT⟩
  have hgs := hg.contMDiffOn_interior.mono
    (show Ioo s d ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun _ hq => ⟨⟨(hband hq.1).1, (hband hq.1).2.trans_le hTb⟩, hq.2⟩)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (hband.trans Ioo_subset_Ico_self) Subset.rfl)
  have hexp : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => Real.exp (α * kernelPotential S.base.metric K q.1 T p q.2))
      (Ioo s d ×ˢ univ) :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (contMDiffOn_const.mul hf)
  have hu := (hK.smooth.contMDiffOn_fixed_pole hTb p).mono
    (prod_mono (hband.trans Ioo_subset_Ico_self) Subset.rfl)
  have hd := heat_adjoint_pairing_hasDerivAt isOpen_Ioo ht S.base.metric
    (chartGramMatrix_joint_contMDiffOn S.base.metric (Ioo s d) hgs)
    (u := ψ) hψ
    (v := fun r x => Real.exp (α * kernelPotential S.base.metric K r T p x) * K p T x r)
    (hexp.mul hu)
  change HasDerivAt (fun r => ∫ x, ψ r x *
      (Real.exp (α * kernelPotential S.base.metric K r T p x) * K p T x r)
      ∂sliceVolume S.base.metric r)
    (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x) *
      (Real.exp (α * kernelPotential S.base.metric K t T p x) * K p T x t) -
      ψ t x * heatAdjoint S.base.metric (fun r y =>
        Real.exp (α * kernelPotential S.base.metric K r T p y) * K p T y r) t x
      ∂sliceVolume S.base.metric t) t at hd
  have hchange (r : ℝ) (hr : r ∈ Ioo s d) (χ : M → ℝ) :
      (∫ x, χ x * Real.exp (α * kernelPotential S.base.metric K r T p x)
          ∂conjugateKernelMeasure S.base.metric K T p r) =
      ∫ x, χ x * (Real.exp (α * kernelPotential S.base.metric K r T p x) * K p T x r)
        ∂sliceVolume S.base.metric r := by
    have hr0 := hband hr
    rw [conjugateKernelMeasure_of_lt S.base.metric K hr0.2]
    have huk : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y r) :=
      (hK.smooth.contMDiff_spatial hr0.1.le hr0.2 hTb).comp
        (contMDiff_const.prodMk contMDiff_id)
    simp_rw [integral_withDensity_eq_integral_toReal_smul
      huk.continuous.measurable.ennreal_ofReal (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hK.positive r T hr0.1.le hr0.2 hTb p x).le, smul_eq_mul]
    ring
  have hvalue : (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x) *
      (Real.exp (α * kernelPotential S.base.metric K t T p x) * K p T x t) -
      ψ t x * heatAdjoint S.base.metric (fun r y =>
        Real.exp (α * kernelPotential S.base.metric K r T p y) * K p T y r) t x
      ∂sliceVolume S.base.metric t) =
      ∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x +
        α * ψ t x * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) -
          metricScalarAt (S.base.metric t) x) +
        (α ^ 2 - α) * ψ t x * normGradSqFun (S.base.metric t)
          (kernelPotential S.base.metric K t T p) x) *
          Real.exp (α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t := by
    rw [hchange t ht]
    apply integral_congr_ae
    filter_upwards with x
    rw [exp_kernel_density_heatAdjoint_eq S hS hflow hg hK (hband ht) hTb p x α]
    ring
  apply (hd.congr_deriv hvalue).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact hchange r hr (ψ r)

end RicciFlow.Bamler.Entropy
