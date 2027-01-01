/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RicciFlowHeatHessianDefectProof
import RicciFlow.Bamler.Structure.HeatHessianPairGreenProof

/-! # The Hessian energy of a heat flow under Ricci flow

Proof of the child `RicciFlowHeatHessianEnergyStatement` (`RicciFlowHeatHessianDefectProof.lean`)
of Bamler III, Theorem 15.50 (iv). With `U = P_{t₀,·} f` and the kernel measures `ν_r` at the
pole `(p, T)`: `kernelEvolution_gradient_deficit` with terminal time `T` gives
`P_{t₀,T}(|∇f|²)(p) - |∇U_T|²(p) = ∫_{t₀}^{T} D(r) dr`, `D = 2 H + (metric defect)`
(`kernelHeatDissipation_eq_components`), the metric defect vanishes for a Ricci flow
(`IsRicciFlowOn.equation`), and `P_{t₀,T}(|∇f|²)(p) ≤ G₁²` (`ν_{t₀}` is a probability). Hence
`∫_{t₀}^{t₁} H ≤ ∫_{t₀}^{T} H ≤ G₁² / 2`, and `H(r) = ∫ |∇²U_r|² dν_r`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`RicciFlowHeatHessianEnergyStatement` holds.** -/
theorem ricciFlowHeatHessianEnergy : RicciFlowHeatHessianEnergyStatement.{u} E := by
  intro _ M _ _ _ _ _ g J K a T p hRF hJ hK f G₁ t₀ t₁ hf hat₀ h01 ht₁T hgrad
  have : BorelSpace M := ⟨rfl⟩
  have hg : MetricFamilyLocallySmoothOn g a T := thm1550HHD_metricSmooth hRF hJ
  have h0T : t₀ < T := h01.trans_lt ht₁T
  -- the observed Hessian energy `H(r) = P_{r,T}(|∇²U_r|²)(p)`
  set H : ℝ → ℝ := kernelHeatHessianEnergy g K t₀ T f p with hHdef
  have hHc : ContinuousOn H (Icc t₀ T) :=
    kernelHeatHessianEnergy_continuousOn hK hg hat₀ h0T le_rfl f hf p
  have hH0 : ∀ r ∈ Icc t₀ T, 0 ≤ H r := fun r hr =>
    kernelHeatHessianEnergy_nonneg hK hat₀ le_rfl hr f p
  -- the metric defect vanishes along a Ricci flow
  have hMd : ∀ r ∈ Icc t₀ T, kernelHeatMetricDefect g K t₀ T f p r = 0 := by
    intro r hr
    have hz : heatMetricDefect g t₀ T (kernelEvolution g K t₀ f) r = fun _ => 0 := by
      funext y
      set V := gradientFun (g r) (kernelEvolution g K t₀ f r) y
      have hd := (hRF.equation r (hJ ⟨hat₀.trans hr.1, hr.2⟩) y V V).mono
        (fun q hq => hJ ⟨hat₀.trans hq.1, hq.2⟩ : Icc t₀ T ⊆ J)
      simp only [heatMetricDefect]
      rw [hd.derivWithin (uniqueDiffOn_Icc h0T r hr)]
      ring
    simp only [kernelHeatMetricDefect, hz]
    rw [hK.kernelEvolution_eq_integral (hat₀.trans hr.1) hr.2 le_rfl, integral_zero]
  -- the energy identity on `[t₀, T]`
  have hdef := kernelEvolution_gradient_deficit hK hg hat₀ h0T le_rfl f hf p
  have hDeq : ∀ r ∈ Icc t₀ T, kernelHeatDissipation g K t₀ T f p r = 2 * H r := by
    intro r hr
    rw [kernelHeatDissipation_eq_components hK hg hat₀ h0T le_rfl f hf p r hr, hMd r hr,
      add_zero]
  have hint : ∫ r in t₀..T, kernelHeatDissipation g K t₀ T f p r = ∫ r in t₀..T, 2 * H r := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le h0T.le] at hr
    exact hDeq r hr
  rw [hint] at hdef
  have hP : kernelEvolution g K t₀
      (fun y => (g t₀).inner y (gradientFun (g t₀) f y) (gradientFun (g t₀) f y)) T p ≤ G₁ ^ 2 := by
    have := hK.isProbabilityMeasure_conjugate hat₀ h0T.le le_rfl p
    rw [hK.kernelEvolution_eq_integral hat₀ h0T.le le_rfl]
    calc ∫ y, (g t₀).inner y (gradientFun (g t₀) f y) (gradientFun (g t₀) f y)
          ∂conjugateKernelMeasure g K T p t₀ ≤ ∫ _y, G₁ ^ 2 ∂conjugateKernelMeasure g K T p t₀ :=
          integral_mono_of_nonneg (Eventually.of_forall fun y => metric_inner_self_nonneg _ _ _)
            (integrable_const _) (Eventually.of_forall hgrad)
      _ = G₁ ^ 2 := by simp
  have hUT : 0 ≤ (g T).inner p (gradientFun (g T) (kernelEvolution g K t₀ f T) p)
      (gradientFun (g T) (kernelEvolution g K t₀ f T) p) := metric_inner_self_nonneg _ _ _
  have hIH : ∫ r in t₀..T, H r ≤ G₁ ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul] at hdef
    linarith
  -- pass to the lintegral over `[t₀, t₁]`
  have hHint : IntegrableOn H (Icc t₀ T) := hHc.integrableOn_compact isCompact_Icc
  have hpt : ∀ r ∈ Icc t₀ t₁, ∫⁻ x, ENNReal.ofReal
      (normSq0S (g r) x 2 (hessTensorAt (g r) (kernelEvolution g K t₀ f r) x))
      ∂conjugateKernelMeasure g K T p r = ENNReal.ofReal (H r) := by
    intro r hr
    have hrT : r ∈ Icc t₀ T := ⟨hr.1, hr.2.trans ht₁T.le⟩
    have := hK.isProbabilityMeasure_conjugate (hat₀.trans hr.1) hrT.2 le_rfl p
    have hc := (kernelHeatBochner_components_contMDiffOn hK hg hat₀ h0T le_rfl f hf).1
    have hcr : Continuous fun y => normSq0S (g r) y 2
        (hessTensorAt (g r) (kernelEvolution g K t₀ f r) y) :=
      continuousOn_univ.mp (hc.continuousOn.comp (f := fun y : M => (r, y)) (s := univ)
        (continuous_const.prodMk continuous_id).continuousOn (fun y _ => ⟨hrT, mem_univ y⟩))
    rw [hHdef, kernelHeatHessianEnergy, hK.kernelEvolution_eq_integral (hat₀.trans hr.1) hrT.2
      le_rfl, ofReal_integral_eq_lintegral_ofReal
        (hcr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun y => normSq0S_nonneg _ _ _ _)]
  calc ∫⁻ r in Icc t₀ t₁, ∫⁻ x, ENNReal.ofReal
          (normSq0S (g r) x 2 (hessTensorAt (g r) (kernelEvolution g K t₀ f r) x))
          ∂conjugateKernelMeasure g K T p r
        = ∫⁻ r in Icc t₀ t₁, ENNReal.ofReal (H r) := setLIntegral_congr_fun measurableSet_Icc hpt
    _ ≤ ∫⁻ r in Icc t₀ T, ENNReal.ofReal (H r) :=
        lintegral_mono_set (Icc_subset_Icc_right ht₁T.le)
    _ = ENNReal.ofReal (∫ r in Icc t₀ T, H r) :=
        (ofReal_integral_eq_lintegral_ofReal hHint
          ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hH0))).symm
    _ ≤ ENNReal.ofReal (G₁ ^ 2 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h0T.le]

/-- **`RicciFlowHeatHessianDefectStatement` over its two open children**, the Duhamel estimate
and the polarized Bochner bound; the Green and energy children are proved
(`heatHessianPairGreen`, `ricciFlowHeatHessianEnergy`). -/
theorem ricciFlowHeatHessianDefect_of_duhamel_bochner
    (hDu : HeatKernelDuhamelL1Statement.{u} E) (hBo : RicciFlowHeatHessianBochnerStatement.{u} E) :
    RicciFlowHeatHessianDefectStatement.{u} E :=
  ricciFlowHeatHessianDefect_of_children heatHessianPairGreen hDu hBo ricciFlowHeatHessianEnergy

end RicciFlow.Bamler.Structure
