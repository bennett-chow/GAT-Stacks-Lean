/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitPotentialVolumeEnergy
import RicciFlow.Bamler.Structure.StaticSlicingEnergyBudget
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity

/-! # Static-only ordinary-volume energy for actual slicing

The actual original potential has the time-energy budget obtained from the
static-only fourth moment and exact ordinary-volume normalization.
No almost-selfsimilarity or joint two-coordinate fiber-energy measurability
is required.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Literal staticity and the original unit entropy budget suffice for
successive coarea's actual ordinary-volume time energy. No selfsimilarity or
joint two-coordinate fiber-energy measurability is required. -/
theorem ClosedUnitRicciSource.static_slicing_potential_lintegral_measurable_and_le
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc 0 (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hst : X.almostStatic δ) :
    let H := fun t => ∫⁻ x, ENNReal.ofReal
      (normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint x))
      ∂sliceVolume X.data.S.base.metric t
    AEMeasurable H (volume.restrict (Ioo (-2 : ℝ) (-1))) ∧
      (∫⁻ t in Ioo (-2 : ℝ) (-1), H t) ≤ ENNReal.ofReal
        (4 * (4 * Real.pi) ^ 2 *
          (improvedL2TimeConstant 4 (A + 20) * |Real.log (1 / 2)|)) := by
  let f := fun t => kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint
  let q := fun t => normGradSqFun (X.data.S.base.metric t) (f t)
  let ν := fun t => conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t
  let G := fun t => ∫ x, q t x ^ 2 ∂ν t
  let W := fun t x => q t x ^ 2 * Real.exp (-f t x)
  let Etime := fun t => ∫ x, W t x ∂sliceVolume X.data.S.base.metric t
  let H := fun t => ∫⁻ x, ENNReal.ofReal (W t x) ∂sliceVolume X.data.S.base.metric t
  have hG : ContinuousOn G (Icc (-2 : ℝ) (-1)) ∧
      IntegrableOn G (Icc (-2 : ℝ) (-1)) ∧
      (∫ t in (-2 : ℝ)..(-1), G t) ≤
        improvedL2TimeConstant 4 (A + 20) * |Real.log (1 / 2)| := by
    simpa only [G, q, f, ν, htime] using
      X.potential_fourth_slicing_integrable_and_le_of_static hdim A htime hδ ha hJ hN hst
  obtain ⟨hGc, hGi, hGb⟩ := hG
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hband (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) :
      X.kernelStart ≤ t ∧ t < X.time :=
    ⟨by linarith only [ha4, ht.1], by rw [htime]; linarith only [ht.2]⟩
  have heq (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) :
      Etime t = (4 * Real.pi * (-t)) ^ 2 * G t := by
    simpa only [Etime, W, G, ν, f, htime, zero_sub] using
      X.integral_potential_weight_eq_conjugate hdim (hband t ht).1 (hband t ht).2
        (fun x => q t x ^ 2)
  have hfactor : ContinuousOn (fun t : ℝ => (4 * Real.pi * (-t)) ^ 2)
      (Icc (-2 : ℝ) (-1)) := by fun_prop
  have hEc : ContinuousOn Etime (Icc (-2 : ℝ) (-1)) :=
    (hfactor.mul hGc).congr heq
  have hEi : IntegrableOn Etime (Icc (-2 : ℝ) (-1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
      (hEc.intervalIntegrable_of_Icc (by norm_num))
  have hpoint (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) :
      Etime t ≤ (4 * (4 * Real.pi) ^ 2) * G t := by
    rw [heq t ht]
    have hG : 0 ≤ G t := integral_nonneg fun x => sq_nonneg _
    have hτ : (-t) ^ 2 ≤ 4 := by nlinarith only [ht.1, ht.2]
    have hp := mul_le_mul_of_nonneg_right hτ
      (mul_nonneg (sq_nonneg (4 * Real.pi)) hG)
    nlinarith only [hp]
  have hEb : (∫ t in (-2 : ℝ)..(-1), Etime t) ≤
      4 * (4 * Real.pi) ^ 2 *
        (improvedL2TimeConstant 4 (A + 20) * |Real.log (1 / 2)|) := by
    have hEi' := (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (-2 : ℝ) ≤ -1)).mpr hEi
    have hGi' := (intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (-2 : ℝ) ≤ -1)).mpr hGi
    have hb := intervalIntegral.integral_mono_on (by norm_num : (-2 : ℝ) ≤ -1)
      hEi' (hGi'.const_mul (4 * (4 * Real.pi) ^ 2)) hpoint
    rw [intervalIntegral.integral_const_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hGb (by positivity))
  have hnonneg (t : ℝ) : 0 ≤ Etime t :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hHeq (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1)) :
      H t = ENNReal.ofReal (Etime t) := by
    have hf := kernelPotential_contMDiff X.isKernel (hband t ⟨ht.1.le, ht.2.le⟩).1
      (hband t ⟨ht.1.le, ht.2.le⟩).2 le_rfl X.data.basepoint
    have hW : Continuous (W t) :=
      ((normGradSqFun_continuous (X.data.S.base.metric t) hf).pow 2).mul
        (Real.continuous_exp.comp hf.continuous.neg)
    let _ : IsFiniteMeasure (sliceVolume X.data.S.base.metric t) :=
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
        (X.data.S.base.metric t)
    have hWi : Integrable (W t) (sliceVolume X.data.S.base.metric t) :=
      hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (ofReal_integral_eq_lintegral_ofReal hWi
      (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).symm
  have hae : H =ᵐ[volume.restrict (Ioo (-2 : ℝ) (-1))]
      fun t => ENNReal.ofReal (Etime t) :=
    ae_restrict_of_forall_mem measurableSet_Ioo hHeq
  have hHm : AEMeasurable (fun t => ENNReal.ofReal (Etime t))
      (volume.restrict (Ioo (-2 : ℝ) (-1))) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (hEc.mono Ioo_subset_Icc_self)).aemeasurable measurableSet_Ioo
  refine ⟨hHm.congr hae.symm, ?_⟩
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
    (hEi.mono_set Ioo_subset_Icc_self) (ae_of_all _ hnonneg)]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  exact hEb

end RicciFlow.Bamler.Structure
