/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.UnitPotentialVolumeEnergy
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity

/-! # Actual ordinary-volume energy budget for successive slicing

The same source potential has a continuous macroscopic spatial energy on the
closed slicing band. Its time integral is at most `2048 (4π)²`, derived from
the supplied selfsimilar/static tests and exact ordinary-volume normalization.
This is the actual measurable time energy needed before selecting the time;
no joint measurability of the two-coordinate fiber energy is assumed.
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

/-- The ordinary-volume fourth potential-gradient energy is continuous and
integrable on the slicing band, with a uniform budget derived on the actual row. -/
theorem ClosedUnitRicciSource.slicing_potential_energy_continuous_integrable_and_le
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hss : IsAlmostSelfsimilar X.data.S X.kernel X.time δ 1 X.data.basepoint)
    (hst : X.almostStatic δ) :
    let E := fun t => ∫ x, normGradSqFun (X.data.S.base.metric t)
      (kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint) x ^ 2 *
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint x)
        ∂sliceVolume X.data.S.base.metric t
    ContinuousOn E (Icc (X.time - 2) (X.time - 1)) ∧
      IntegrableOn E (Icc (X.time - 2) (X.time - 1)) ∧
      (∫ t in (X.time - 2)..(X.time - 1), E t) ≤ 2048 * (4 * Real.pi) ^ 2 := by
  let f := fun t => kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint
  let q := fun t => normGradSqFun (X.data.S.base.metric t) (f t)
  let ν := fun t => conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint t
  let E := fun t => ∫ x, q t x ^ 2 * Real.exp (-f t x) ∂sliceVolume X.data.S.base.metric t
  let F := fun t => ∫ x, (X.time - t) ^ 4 * q t x ^ 2 ∂ν t
  let G := fun t x => (4 * Real.pi * (X.time - t)) ^ 2 * q t x ^ 2
  have hinv : 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hss.epsilon_pos]
    linarith only [hδ]
  have ha2 : X.kernelStart ≤ X.time - 2 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one] at hh
    linarith only [hh, hinv]
  have htime : Icc (X.time - 2) (X.time - 1) ⊆ Ico X.kernelStart X.time :=
    fun t ht => ⟨ha2.trans ht.1, by linarith only [ht.2]⟩
  have hwindow : Icc (X.time - 2) (X.time - 1) ⊆ Icc X.kernelStart X.time :=
    fun t ht => ⟨(htime ht).1, (htime ht).2.le⟩
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hm := hg.contMDiffOn.mono (prod_mono hwindow Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier X.isKernel le_rfl X.data.basepoint).mono
    (prod_mono htime Subset.rfl)
  have hq := gradient_norm_sq_continuousOn_family X.data.S.base.metric hm f hf
  have hτ : ContinuousOn (fun z : ℝ × X.data.M => X.time - z.1)
      (Icc (X.time - 2) (X.time - 1) ×ˢ univ) := continuousOn_const.sub continuousOn_fst
  have hG : ContinuousOn (Function.uncurry G) (Icc (X.time - 2) (X.time - 1) ×ˢ univ) :=
    ((continuousOn_const.mul hτ).pow 2).mul (hq.pow 2)
  have hGc := X.isKernel.continuousOn_conjugate_moving_integral hg
    (by linarith only [ha2] : X.kernelStart < X.time) le_rfl X.data.basepoint hwindow G hG
  have heq (t : ℝ) (ht : t ∈ Icc (X.time - 2) (X.time - 1)) :
      E t = ∫ x, G t x ∂ν t := by
    dsimp only [E, f, G, ν]
    rw [X.integral_potential_weight_eq_conjugate hdim (htime ht).1 (htime ht).2
      (fun x => q t x ^ 2), integral_const_mul]
  have hEc : ContinuousOn E (Icc (X.time - 2) (X.time - 1)) := hGc.congr heq
  have hord : X.time - 2 ≤ X.time - 1 := by linarith
  obtain ⟨hFi, hFb⟩ := X.potential_gradient_fourth_on_slicing_band hdim hδ ha hJ hss hst
  have hEi : IntervalIntegrable E volume (X.time - 2) (X.time - 1) :=
    hEc.intervalIntegrable_of_Icc hord
  have hFi' : IntervalIntegrable F volume (X.time - 2) (X.time - 1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hord).mpr hFi
  have hpoint (t : ℝ) (ht : t ∈ Icc (X.time - 2) (X.time - 1)) :
      E t ≤ (4 * Real.pi) ^ 2 * F t :=
    X.potential_gradient_volume_energy_le_conjugate_moment hdim (htime ht).1 ht
  have hb := intervalIntegral.integral_mono_on hord hEi (hFi'.const_mul ((4 * Real.pi) ^ 2)) hpoint
  rw [intervalIntegral.integral_const_mul] at hb
  refine ⟨hEc, (intervalIntegrable_iff_integrableOn_Icc_of_le hord).mp hEi, ?_⟩
  calc
    _ ≤ (4 * Real.pi) ^ 2 * ∫ t in (X.time - 2)..(X.time - 1), F t := hb
    _ ≤ (4 * Real.pi) ^ 2 * 2048 := mul_le_mul_of_nonneg_left hFb (sq_nonneg _)
    _ = 2048 * (4 * Real.pi) ^ 2 := mul_comm _ _

/-- The same actual spatial energy, in the nonnegative-integral form needed
by successive time/level selection. Its measurability and uniform time budget
are derived from the source tests, rather than requested from a fiber producer. -/
theorem ClosedUnitRicciSource.slicing_potential_lintegral_measurable_and_le
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hss : IsAlmostSelfsimilar X.data.S X.kernel X.time δ 1 X.data.basepoint)
    (hst : X.almostStatic δ) :
    let H := fun t => ∫⁻ x, ENNReal.ofReal
      (normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint) x ^ 2 *
          Real.exp (-kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint x))
      ∂sliceVolume X.data.S.base.metric t
    AEMeasurable H (volume.restrict (Ioo (X.time - 2) (X.time - 1))) ∧
      (∫⁻ t in Ioo (X.time - 2) (X.time - 1), H t) ≤
        ENNReal.ofReal (2048 * (4 * Real.pi) ^ 2) := by
  let f := fun t => kernelPotential X.data.S.base.metric X.kernel t X.time X.data.basepoint
  let W := fun t x => normGradSqFun (X.data.S.base.metric t) (f t) x ^ 2 * Real.exp (-f t x)
  let E := fun t => ∫ x, W t x ∂sliceVolume X.data.S.base.metric t
  let H := fun t => ∫⁻ x, ENNReal.ofReal (W t x) ∂sliceVolume X.data.S.base.metric t
  obtain ⟨hEc, hEi, hEb⟩ :=
    X.slicing_potential_energy_continuous_integrable_and_le hdim hδ ha hJ hss hst
  have hnonneg (t : ℝ) : 0 ≤ E t :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hinv : 2 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hss.epsilon_pos]
    linarith only [hδ]
  have ha2 : X.kernelStart ≤ X.time - 2 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one] at hh
    linarith only [hh, hinv]
  have heq (t : ℝ) (ht : t ∈ Ioo (X.time - 2) (X.time - 1)) :
      H t = ENNReal.ofReal (E t) := by
    have htstart : X.kernelStart ≤ t := ha2.trans ht.1.le
    have htend : t < X.time := by linarith only [ht.2]
    have hf := kernelPotential_contMDiff X.isKernel htstart htend le_rfl X.data.basepoint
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
  have hae : H =ᵐ[volume.restrict (Ioo (X.time - 2) (X.time - 1))]
      fun t => ENNReal.ofReal (E t) :=
    ae_restrict_of_forall_mem measurableSet_Ioo heq
  have hEc' : ContinuousOn E (Ioo (X.time - 2) (X.time - 1)) :=
    hEc.mono Ioo_subset_Icc_self
  have hHm : AEMeasurable (fun t => ENNReal.ofReal (E t))
      (volume.restrict (Ioo (X.time - 2) (X.time - 1))) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hEc').aemeasurable measurableSet_Ioo
  refine ⟨hHm.congr hae.symm, ?_⟩
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
    (hEi.mono_set Ioo_subset_Icc_self) (ae_of_all _ hnonneg)]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  exact hEb

end RicciFlow.Bamler.Structure
