/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution
import RicciFlow.Analysis.Heat.Evolving.KernelExpectation

/-!
# Evolution of the exponentially weighted actual conjugate measure

Computing the adjoint of the tilted density eliminates spatial cross terms
before integration. The resulting signed-test identity supplies the scalar
curvature calculation in Bamler III `eq_int_tauR_computation`.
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

/-- The actual exponentially tilted density has this exact adjoint source.
The identity is valid for every real exponent. -/
theorem exp_kernel_density_heatAdjoint_eq
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p x : M) (α : ℝ) :
    let f := kernelPotential S.base.metric K t T p
    heatAdjoint S.base.metric (fun r y =>
      Real.exp (α * kernelPotential S.base.metric K r T p y) * K p T y r) t x =
    (α * (metricScalarAt (S.base.metric t) x - (Module.finrank ℝ E : ℝ) / (2 * (T - t))) +
      α * (1 - α) * normGradSqFun (S.base.metric t) f x) *
      Real.exp (α * f x) * K p T x t := by
  let g := S.base.metric t
  let u := fun y => K p T y t
  let f := kernelPotential S.base.metric K t T p
  have hu : ContMDiff I 𝓘(ℝ) ∞ u :=
    (hK.smooth.contMDiff_spatial ht.1.le ht.2 hTb).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨⟨ht.1.le, ht.2⟩, mem_univ y⟩)
  have hdu := (hK.adjoint t T ht.1.le ht.2 hTb p x).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  rw [volumeRateWithin_eq_neg_scalar S hS ⟨ht.1, ht.2.trans_le hTb⟩ (hflow ht) x,
    neg_mul, sub_neg_eq_add] at hdu
  have hde := ((kernelPotential_earlier_hasDerivAt S hS hflow hg hK ht hTb p x).const_mul α).exp
  have hd := hde.mul hdu
  have hl : laplacian (LeviCivita g) g (fun y => α * f y) x =
      α * laplacian (LeviCivita g) g f x :=
    laplacian_const_smul (LeviCivita g) g α (hf.mdifferentiable (by simp))
      ((gradFun_contMDiff_total g hf).mdifferentiableAt (by simp))
  have hg' : gradientFun g (fun y => α * f y) x = α • gradientFun g f x :=
    gradientFun_const_smul g α (hf.mdifferentiableAt (by simp))
  have hgu : gradientFun g u x = -u x • gradientFun g f x := by
    have hh := density_grad g (Module.finrank ℝ E) (T - t)
      (perelmanPotential (Module.finrank ℝ E) (T - t) u) x
    rw [density_potential _ u (sub_pos.mpr ht.2) (hK.positive t T ht.1.le ht.2 hTb p),
      perelmanPotential_eq_kernelPotential hK ht.1.le ht.2 hTb p] at hh
    exact hh
  have hlap := laplacian_exp_mul (LeviCivita g) g (φ := fun y => α * f y) (f := u)
    (((contMDiff_const (c := α)).mul hf).contMDiffAt.of_le (by simp))
    (hu.contMDiffAt.of_le (by simp)) (x := x)
  rw [hl, hg', hgu] at hlap
  simp only [map_smul, smul_apply, smul_eq_mul] at hlap
  dsimp only
  erw [heatAdjoint_eq_ricci_at S hS (hflow ht), hd.deriv]
  change -(Real.exp (α * f x) * (α * (-laplacian (LeviCivita g) g f x +
      normGradSqFun g f x - metricScalarAt g x + _)) * u x +
      Real.exp (α * f x) * (-laplacian (LeviCivita g) g u x + metricScalarAt g x * u x)) -
      laplacian (LeviCivita g) g (fun y => Real.exp (α * f y) * u y) x +
      metricScalarAt g x * (Real.exp (α * f x) * u x) = _
  rw [hlap]
  change -(Real.exp (α * f x) * (α * (-laplacian (LeviCivita g) g f x +
      normGradSqFun g f x - metricScalarAt g x + _)) * u x +
      Real.exp (α * f x) * (-laplacian (LeviCivita g) g u x + metricScalarAt g x * u x)) -
      Real.exp (α * f x) * (laplacian (LeviCivita g) g u x +
        2 * (-u x * (α * normGradSqFun g f x)) +
        (α * laplacian (LeviCivita g) g f x + α * (α * normGradSqFun g f x)) * u x) +
      metricScalarAt g x * (Real.exp (α * f x) * u x) = _
  change _ = (α * (metricScalarAt g x - (Module.finrank ℝ E : ℝ) / (2 * (T - t))) +
    α * (1 - α) * normGradSqFun g f x) * Real.exp (α * f x) * u x
  ring

/-- Exact evolution of the actual exponential-weight expectation of any smooth
signed test. The time interval ends strictly before the kernel pole. -/
theorem integral_exp_kernelPotential_test_hasDerivAt
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p : M) (α : ℝ)
    {ψ : ℝ → M → ℝ}
    (hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry ψ) (Ioo a T ×ˢ univ)) :
    let f := fun r => kernelPotential S.base.metric K r T p
    HasDerivAt (fun r => ∫ x, ψ r x * Real.exp (α * f r x)
      ∂conjugateKernelMeasure S.base.metric K T p r)
      (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x +
        α * ψ t x * ((Module.finrank ℝ E : ℝ) / (2 * (T - t)) -
          metricScalarAt (S.base.metric t) x) +
        (α ^ 2 - α) * ψ t x * normGradSqFun (S.base.metric t) (f t) x) *
          Real.exp (α * f t x)
        ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  have hgs := hg.contMDiffOn_interior.mono
    (show Ioo a T ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun _ hq => ⟨⟨hq.1.1, hq.1.2.trans_le hTb⟩, hq.2⟩)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hexp : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => Real.exp (α * kernelPotential S.base.metric K q.1 T p q.2))
      (Ioo a T ×ˢ univ) :=
    Real.contDiff_exp.contMDiff.comp_contMDiffOn (contMDiffOn_const.mul hf)
  have hu := (hK.smooth.contMDiffOn_fixed_pole hTb p).mono
    (prod_mono Ioo_subset_Ico_self Subset.rfl)
  have hd := heat_adjoint_pairing_hasDerivAt isOpen_Ioo ht S.base.metric
    (chartGramMatrix_joint_contMDiffOn S.base.metric (Ioo a T) hgs)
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
  have hchange (r : ℝ) (hr : r ∈ Ioo a T) (χ : M → ℝ) :
      (∫ x, χ x * Real.exp (α * kernelPotential S.base.metric K r T p x)
          ∂conjugateKernelMeasure S.base.metric K T p r) =
      ∫ x, χ x * (Real.exp (α * kernelPotential S.base.metric K r T p x) * K p T x r)
        ∂sliceVolume S.base.metric r := by
    rw [conjugateKernelMeasure_of_lt S.base.metric K hr.2]
    have huk : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y r) :=
      (hK.smooth.contMDiff_spatial hr.1.le hr.2 hTb).comp
        (contMDiff_const.prodMk contMDiff_id)
    simp_rw [integral_withDensity_eq_integral_toReal_smul
      huk.continuous.measurable.ennreal_ofReal (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hK.positive r T hr.1.le hr.2 hTb p x).le, smul_eq_mul]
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
    rw [exp_kernel_density_heatAdjoint_eq S hS hflow hg hK ht hTb p x α]
    ring
  apply (hd.congr_deriv hvalue).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact hchange r hr (ψ r)

end RicciFlow.Bamler.Entropy
