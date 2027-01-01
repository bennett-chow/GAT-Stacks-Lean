/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OrderedTwoJacobianError
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Bamler.Structure.StrongSplittingExpHessianSmall
import RicciFlow.Bamler.Structure.MacroJacobianTimeCutoff
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Actual cutoff-weighted Hessian smallness on the fixed macro band

The original strong map supplies both the vanishing unweighted energy and
the uniform doubled-weight energy. No weighted source budget is supplied.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- Each actual original-coordinate Hessian has a cutoff-weighted macro
energy bounded by a dimensional multiple of sqrt δ. -/
theorem ClosedUnitRicciSource.original_macro_cutoff_hessian_energy_le
    (hdim : Module.finrank ℝ E = 4) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (hα : α ∈ Icc (0 : ℝ) (1 / 30720)) (i : Fin 2) :
    let g := X.data.S.base.metric
    let f := fun t => kernelPotential g X.kernel t 0 X.data.basepoint
    let ν := fun t => conjugateKernelMeasure g X.kernel 0 X.data.basepoint t
    let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
    IntegrableOn (fun t => ∫ x, macroJacobianTimeCutoff t * H t x *
      Real.exp (α * f t x) ∂ν t) (Icc (-4 : ℝ) (-1 / 2)) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, macroJacobianTimeCutoff t * H t x *
        Real.exp (α * f t x) ∂ν t) ≤
        Real.sqrt (8 * δ) * Real.sqrt (385 * Real.sqrt (Real.exp 44)) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 X.data.basepoint t
  let f := fun t => kernelPotential g K t 0 X.data.basepoint
  let H := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let w := fun t x => Real.exp (α * f t x)
  let F := fun t x => macroJacobianTimeCutoff t * H t x * w t x
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have ha' : a ≤ splittingStart 0 δ 1 := by simpa only [a, htime] using ha
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : a ≤ -4 := by
    have hh := ha'
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha4, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht => ⟨(hDtime ht).1, by linarith only [ht.2]⟩
  have hsub : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ.2]
  have hmetric := hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl)
  have hys := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hHc : ContinuousOn (Function.uncurry H) (D ×ˢ univ) := by
    exact hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc (by norm_num))
      hmetric (X.data.isSolution.smoothMetric.metricTensor_cont.mono
        (hDtime.trans (hJ'.trans X.domain.regular_subset))) (y i) hys
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hbefore Subset.rfl)
  have hwc : ContinuousOn (Function.uncurry w) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul α)
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => macroJacobianTimeCutoff z.1)
      (D ×ˢ univ) := (macroJacobianTimeCutoff_contDiff.continuous.comp continuous_fst).continuousOn
  have hFc : ContinuousOn (Function.uncurry F) (D ×ˢ univ) :=
    ((hχc.mul hHc).mul hwc).congr (fun _ _ => rfl)
  have hFmean := hK.continuousOn_conjugate_moving_integral hg
    (by linarith only [ha4] : a < 0) le_rfl X.data.basepoint hDtime F hFc
  have hfull := hy.exp_hessian_energy_integrable_and_le_sqrt_error
    X.data.isSolution hK hg ha' le_rfl
    (Ioo_subset_Icc_self.trans hJ') (hJ'.trans X.domain.regular_subset)
    hδ.1 (by norm_num : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (by norm_num : (0 : ℝ) < 1)
    (by norm_num; exact hδ.2.trans (by norm_num) : δ ≤ (min (1 / 4 : ℝ) (1 / 4)) ^ 2 / 2)
    (show α ∈ Icc (0 : ℝ) (1 / 8) from ⟨hα.1, hα.2.trans (by norm_num)⟩) i
  have hfull' : IntegrableOn (fun t => ∫ x, H t x * w t x ∂ν t)
      (Icc (-4 : ℝ) (-1 / 4)) ∧
      (∫ t in (-4 : ℝ)..(-1 / 4), ∫ x, H t x * w t x ∂ν t) ≤
        Real.sqrt (8 * δ) * Real.sqrt (385 * Real.sqrt (Real.exp 44)) := by
    have hc : Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) *
        (1 + 6 * (Module.finrank ℝ E : ℝ) / (min (1 / 4 : ℝ) (1 / 4)) ^ 2) =
        385 * Real.sqrt (Real.exp 44) := by
      norm_num only [hdim, Nat.cast_ofNat, min_self]
      ring
    have hs : splittingStart (0 : ℝ) (1 / 4) 1 = -4 := by norm_num [splittingStart]
    have hd : splittingEnd (0 : ℝ) (1 / 4) 1 = -1 / 4 := by norm_num [splittingEnd]
    change IntegrableOn (fun t => ∫ x, H t x * w t x ∂ν t)
        (Icc (splittingStart 0 (1 / 4) 1) (splittingEnd 0 (1 / 4) 1)) ∧
      (∫ t in (splittingStart 0 (1 / 4) 1)..(splittingEnd 0 (1 / 4) 1),
        ∫ x, H t x * w t x ∂ν t) ≤ Real.sqrt (2 * δ / (1 / 4)) *
          Real.sqrt (Real.sqrt (Real.exp (11 * (Module.finrank ℝ E : ℝ))) *
            (1 + 6 * (Module.finrank ℝ E : ℝ) / (min (1 / 4 : ℝ) (1 / 4)) ^ 2)) at hfull
    rw [hs, hd, hc, show 2 * δ / (1 / 4 : ℝ) = 8 * δ by ring] at hfull
    exact hfull
  have hiHfull : IntervalIntegrable (fun t => ∫ x, H t x * w t x ∂ν t)
      volume (-4) (-1 / 4) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hfull'.1
  have hiHsmall : IntervalIntegrable (fun t => ∫ x, H t x * w t x ∂ν t)
      volume (-4) (-1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hfull'.1.mono_set (Icc_subset_Icc le_rfl (by norm_num)))
  have hHWc : ContinuousOn (Function.uncurry (fun t x => H t x * w t x))
      (D ×ˢ univ) := (hHc.mul hwc).congr (fun _ _ => rfl)
  have hspace (t : ℝ) (ht : t ∈ D) : (∫ x, F t x ∂ν t) ≤
      ∫ x, H t x * w t x ∂ν t := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hDtime ht).1 (hDtime ht).2 le_rfl X.data.basepoint
    have hiF := (continuousOn_univ.mp (hFc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hiH := (continuousOn_univ.mp
      (hHWc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    apply integral_mono hiF hiH
    intro x
    have hnonneg : 0 ≤ H t x * w t x := mul_nonneg
      (normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (y i t) x))
      (Real.exp_nonneg (α * f t x))
    have hh := mul_le_mul_of_nonneg_right (macroJacobianTimeCutoff_mem_Icc t).2 hnonneg
    change macroJacobianTimeCutoff t * H t x * w t x ≤ H t x * w t x
    simpa only [one_mul, mul_assoc] using hh
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (hFmean.intervalIntegrable_of_Icc (by norm_num)) hiHsmall hspace
  have hbig := intervalIntegral.integral_mono_interval (le_rfl : (-4 : ℝ) ≤ -4)
    (by norm_num : (-4 : ℝ) ≤ -1 / 2) (by norm_num : (-1 / 2 : ℝ) ≤ -1 / 4)
    (Filter.Eventually.of_forall (fun t => integral_nonneg
      (fun x => mul_nonneg (normSq0S_nonneg _ _ _ _) (Real.exp_nonneg _)))) hiHfull
  exact ⟨hFmean.integrableOn_Icc, hmono.trans (hbig.trans hfull'.2)⟩
end RicciFlow.Bamler.Structure
