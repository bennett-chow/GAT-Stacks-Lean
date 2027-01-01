/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution
import RicciFlow.Analysis.Heat.Evolving.KernelExpectationLocal

/-! # Evolution of signed potential moments

The adjoint source of the density times its normalized potential removes
the spatial cross terms. Tests need be smooth only on the chosen open
time domain, as needed in Bamler III `eq_ddtau_f_n2_W_u2`.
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

/-- The potential-weighted actual density has this exact adjoint source.
Subtracting a constant from the potential leaves the source unchanged. -/
theorem kernel_potential_density_heatAdjoint_eq
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p x : M) (c : ℝ) :
    let f := kernelPotential S.base.metric K t T p
    heatAdjoint S.base.metric (fun r y =>
      (kernelPotential S.base.metric K r T p y - c) * K p T y r) t x =
    (normGradSqFun (S.base.metric t) f x + metricScalarAt (S.base.metric t) x -
      (Module.finrank ℝ E : ℝ) / (2 * (T - t))) * K p T x t := by
  let g := S.base.metric t
  let v := fun y => K p T y t
  let f := kernelPotential S.base.metric K t T p
  have hv : ContMDiff I 𝓘(ℝ) ∞ v :=
    (hK.smooth.contMDiff_spatial ht.1.le ht.2 hTb).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨⟨ht.1.le, ht.2⟩, mem_univ y⟩)
  have hfc : ContMDiff I 𝓘(ℝ) ∞ (fun y => f y - c) := hf.sub contMDiff_const
  have hdv := (hK.adjoint t T ht.1.le ht.2 hTb p x).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)
  rw [volumeRateWithin_eq_neg_scalar S hS ⟨ht.1, ht.2.trans_le hTb⟩ (hflow ht) x,
    neg_mul, sub_neg_eq_add] at hdv
  have hdf := (kernelPotential_earlier_hasDerivAt S hS hflow hg hK ht hTb p x).sub_const c
  have hd := hdf.mul hdv
  have hgv : gradientFun g v x = -v x • gradientFun g f x := by
    have hh := density_grad g (Module.finrank ℝ E) (T - t)
      (perelmanPotential (Module.finrank ℝ E) (T - t) v) x
    rw [density_potential _ v (sub_pos.mpr ht.2) (hK.positive t T ht.1.le ht.2 hTb p),
      perelmanPotential_eq_kernelPotential hK ht.1.le ht.2 hTb p] at hh
    exact hh
  have hlap := laplacian_mul_at (LeviCivita g) g (x := x)
    (Eventually.of_forall (hfc.mdifferentiable (by simp)))
    (Eventually.of_forall (hv.mdifferentiable (by simp)))
    ((gradFun_contMDiff_total g hfc).mdifferentiableAt (by simp))
    ((gradFun_contMDiff_total g hv).mdifferentiableAt (by simp))
  rw [laplacian_sub_const (LeviCivita g) g c (hf.mdifferentiable (by simp)),
    gradientFun_sub g (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const,
    gradientFun_const, sub_zero, hgv] at hlap
  simp only [map_smul, smul_eq_mul] at hlap
  dsimp only
  erw [heatAdjoint_eq_ricci_at S hS (hflow ht), hd.deriv]
  change -((-laplacian (LeviCivita g) g f x + normGradSqFun g f x -
      metricScalarAt g x + _) * v x +
      (f x - c) * (-laplacian (LeviCivita g) g v x + metricScalarAt g x * v x)) -
    laplacian (LeviCivita g) g (fun y => (f y - c) * v y) x +
      metricScalarAt g x * ((f x - c) * v x) = _
  rw [hlap]
  change -((-laplacian (LeviCivita g) g f x + normGradSqFun g f x -
      metricScalarAt g x + _) * v x +
      (f x - c) * (-laplacian (LeviCivita g) g v x + metricScalarAt g x * v x)) -
    ((f x - c) * laplacian (LeviCivita g) g v x + v x * laplacian (LeviCivita g) g f x +
      2 * (-v x * normGradSqFun g f x)) +
        metricScalarAt g x * ((f x - c) * v x) = _
  ring

/-- The potential moment of a signed test differentiates using its actual
heat residual and the actual kernel energy. Smoothness is local in time. -/
theorem integral_kernelPotential_test_hasDerivAt_on
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    {V : Set ℝ} (hVo : IsOpen V) (hV : V ⊆ Ioo a T) (ht : t ∈ V)
    (hTb : T ≤ b) (p : M) (c : ℝ) {ψ : ℝ → M → ℝ}
    (hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry ψ) (V ×ˢ univ)) :
    let f := fun r => kernelPotential S.base.metric K r T p
    HasDerivAt (fun r => ∫ x, ψ r x * (f r x - c)
      ∂conjugateKernelMeasure S.base.metric K T p r)
      (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x) *
        (f t x - c) - ψ t x * (normGradSqFun (S.base.metric t) (f t) x +
          metricScalarAt (S.base.metric t) x - (Module.finrank ℝ E : ℝ) / (2 * (T - t)))
        ∂conjugateKernelMeasure S.base.metric K T p t) t := by
  have hgs := hg.contMDiffOn_interior.mono
    (show V ×ˢ (univ : Set M) ⊆ Ioo a b ×ˢ univ from
      fun _ hq => ⟨⟨(hV hq.1).1, (hV hq.1).2.trans_le hTb⟩, hq.2⟩)
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono (hV.trans Ioo_subset_Ico_self) Subset.rfl)
  have hv := (hK.smooth.contMDiffOn_fixed_pole hTb p).mono
    (prod_mono (hV.trans Ioo_subset_Ico_self) Subset.rfl)
  have hd := heat_adjoint_pairing_hasDerivAt hVo ht S.base.metric
    (chartGramMatrix_joint_contMDiffOn S.base.metric V hgs) (u := ψ) hψ
    (v := fun r x => (kernelPotential S.base.metric K r T p x - c) * K p T x r)
    ((hf.sub contMDiffOn_const).mul hv)
  change HasDerivAt (fun r => ∫ x, ψ r x *
      ((kernelPotential S.base.metric K r T p x - c) * K p T x r) ∂sliceVolume S.base.metric r)
    (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x) *
      ((kernelPotential S.base.metric K t T p x - c) * K p T x t) -
      ψ t x * heatAdjoint S.base.metric (fun r y =>
        (kernelPotential S.base.metric K r T p y - c) * K p T y r) t x
      ∂sliceVolume S.base.metric t) t at hd
  have hchange (r : ℝ) (hr : r ∈ V) (χ : M → ℝ) :
      (∫ x, χ x ∂conjugateKernelMeasure S.base.metric K T p r) =
      ∫ x, χ x * K p T x r ∂sliceVolume S.base.metric r := by
    rw [conjugateKernelMeasure_of_lt S.base.metric K (hV hr).2]
    have huk : ContMDiff I 𝓘(ℝ) ∞ (fun y => K p T y r) :=
      (hK.smooth.contMDiff_spatial (hV hr).1.le (hV hr).2 hTb).comp
        (contMDiff_const.prodMk contMDiff_id)
    rw [integral_withDensity_eq_integral_toReal_smul
      huk.continuous.measurable.ennreal_ofReal (by simp)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [ENNReal.toReal_ofReal (hK.positive r T (hV hr).1.le (hV hr).2 hTb p x).le,
      smul_eq_mul, mul_comm]
  have hvalue : (∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x) *
      ((kernelPotential S.base.metric K t T p x - c) * K p T x t) -
      ψ t x * heatAdjoint S.base.metric (fun r y =>
        (kernelPotential S.base.metric K r T p y - c) * K p T y r) t x
      ∂sliceVolume S.base.metric t) =
    ∫ x, (deriv (fun r => ψ r x) t - sliceLaplacian S.base.metric t (ψ t) x) *
      (kernelPotential S.base.metric K t T p x - c) -
      ψ t x * (normGradSqFun (S.base.metric t) (kernelPotential S.base.metric K t T p) x +
        metricScalarAt (S.base.metric t) x - (Module.finrank ℝ E : ℝ) / (2 * (T - t)))
      ∂conjugateKernelMeasure S.base.metric K T p t := by
    rw [hchange t ht]
    apply integral_congr_ae
    filter_upwards with x
    rw [kernel_potential_density_heatAdjoint_eq S hS hflow hg hK (hV ht) hTb p x c]
    ring
  apply (hd.congr_deriv hvalue).congr_of_eventuallyEq
  filter_upwards [hVo.mem_nhds ht] with r hr
  rw [hchange r hr]
  apply integral_congr_ae
  filter_upwards with x
  ring

end RicciFlow.Bamler.Entropy
