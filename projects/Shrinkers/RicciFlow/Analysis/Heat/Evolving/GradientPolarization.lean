/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.BackwardTimeWeightIntegrability
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Geometry.Operator.Gradient.Polarization

/-! # Integrated polarization of gradient almost constancy

The actual inner-product error is obtained from the sum and difference
energies. This is the analytic reduction in Bamler III `Cl_nabzizj_qij`;
the source-specific producers of the two energy budgets are separate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Polarization transfers two weighted squared-gradient error budgets to
one weighted inner-product error budget, including time integrability.
No Ricci equation, entropy, selfsimilarity or connectedness is used. -/
theorem weighted_gradient_inner_fluctuation_integrable_and_le_of_sum_sub
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T A B : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (cPlus cMinus : ℝ)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ *
      |normGradSqFun (g t) (fun y => u t y + v t y) x - cPlus|
      ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hB : (∫ t in s..d, ∫ x, (T - t)⁻¹ *
      |normGradSqFun (g t) (fun y => u t y - v t y) x - cMinus|
      ∂conjugateKernelMeasure g K T p t) ≤ B) :
    let F := fun t => ∫ x, (T - t)⁻¹ *
      |(g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (v t) x) - (cPlus - cMinus) / 4|
      ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ (A + B) / 4 := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let qPlus := fun t x => normGradSqFun (g t) (fun y => u t y + v t y) x
  let qMinus := fun t x => normGradSqFun (g t) (fun y => u t y - v t y) x
  let q := fun t x => (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (v t) x)
  let fPlus := fun t x => (T - t)⁻¹ * |qPlus t x - cPlus|
  let fMinus := fun t x => (T - t)⁻¹ * |qMinus t x - cMinus|
  let f := fun t x => (T - t)⁻¹ * |q t x - (cPlus - cMinus) / 4|
  let P := fun t => ∫ x, fPlus t x ∂ν t
  let Q := fun t => ∫ x, fMinus t x ∂ν t
  let F := fun t => ∫ x, f t x ∂ν t
  have htime : Icc s d ⊆ Icc a T := fun t ht => ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have haT := has.trans_lt (hsd.trans_lt hdT)
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htime.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hpc : ContinuousOn (Function.uncurry qPlus) (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric (fun t x => u t x + v t x) (hu.add hv)
  have hmc : ContinuousOn (Function.uncurry qMinus) (Icc s d ×ˢ univ) :=
    gradient_norm_sq_continuousOn_family g hmetric (fun t x => u t x - v t x) (hu.sub hv)
  have hus (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    contMDiffOn_univ.mp
      (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
  have hvs (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (v t) :=
    contMDiffOn_univ.mp
      (hv.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ => ⟨ht, mem_univ _⟩))
  have hpol (t : ℝ) (ht : t ∈ Icc s d) (x : M) : q t x = (qPlus t x - qMinus t x) / 4 := by
    have hp := four_mul_inner_gradient_eq_normGradSq_add_sub (g t)
      ((hus t ht).mdifferentiableAt (by norm_num) (x := x))
      ((hvs t ht).mdifferentiableAt (by norm_num) (x := x))
    dsimp only [q, qPlus, qMinus]
    linarith only [hp]
  have hqc : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ) :=
    ((hpc.sub hmc).div_const 4).congr (fun z hz => hpol z.1 hz.1 z.2)
  have hwc : ContinuousOn (fun z : ℝ × M => (T - z.1)⁻¹) (Icc s d ×ˢ univ) :=
    (continuousOn_const.sub continuousOn_fst).inv₀
      (fun z hz => ne_of_gt (sub_pos.mpr (hz.1.2.trans_lt hdT)))
  have hfpc : ContinuousOn (Function.uncurry fPlus) (Icc s d ×ˢ univ) :=
    hwc.mul (hpc.sub continuousOn_const).abs
  have hfmc : ContinuousOn (Function.uncurry fMinus) (Icc s d ×ˢ univ) :=
    hwc.mul (hmc.sub continuousOn_const).abs
  have hfc : ContinuousOn (Function.uncurry f) (Icc s d ×ˢ univ) :=
    hwc.mul (hqc.sub continuousOn_const).abs
  have hPc : ContinuousOn P (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime fPlus hfpc
  have hQc : ContinuousOn Q (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime fMinus hfmc
  have hFc : ContinuousOn F (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime f hfc
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : F t ≤ (P t + Q t) / 4 := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hi (w : ℝ → M → ℝ)
        (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ)) :
        Integrable (w t) (ν t) :=
      (continuousOn_univ.mp (hw.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hp (x : M) : f t x ≤ (fPlus t x + fMinus t x) / 4 := by
      have hh := mul_le_mul_of_nonneg_left
        (abs_inner_gradient_sub_quarter_sub_le (g t)
          ((hus t ht).mdifferentiableAt (by norm_num) (x := x))
          ((hvs t ht).mdifferentiableAt (by norm_num) (x := x)) cPlus cMinus)
        (inv_nonneg.mpr (sub_nonneg.mpr (ht.2.trans hdT.le)))
      dsimp only [f, fPlus, fMinus, q, qPlus, qMinus]
      calc
        _ ≤ (T - t)⁻¹ *
          (|normGradSqFun (g t) (fun y => u t y + v t y) x - cPlus| +
            |normGradSqFun (g t) (fun y => u t y - v t y) x - cMinus|) / 4 := by
          simpa only [mul_div_assoc] using hh
        _ = _ := by ring
    have hb := integral_mono (hi f hfc) (((hi fPlus hfpc).add (hi fMinus hfmc)).div_const 4) hp
    change (∫ x, f t x ∂ν t) ≤ (∫ x, (fPlus t x + fMinus t x) / 4 ∂ν t) at hb
    rw [integral_div, integral_add (hi fPlus hfpc) (hi fMinus hfmc)] at hb
    exact hb
  have hPi : IntervalIntegrable P volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hPc)
  have hQi : IntervalIntegrable Q volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hQc)
  have hFi : IntervalIntegrable F volume s d :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hsd] using hFc)
  refine ⟨hFc.integrableOn_Icc, ?_⟩
  have hb := intervalIntegral.integral_mono_on hsd hFi ((hPi.add hQi).div_const 4) hpoint
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hPi hQi] at hb
  exact hb.trans (div_le_div_of_nonneg_right (add_le_add hA hB) (by norm_num))


/-- Removing the inverse-time weight gives the ordinary inner-product
error needed in the splitting argument. The only loss is the upper bound
on backward time over the original band. -/
theorem gradient_inner_fluctuation_integrable_and_le_of_weighted_sum_sub
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d T A B : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u v : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ))
    (cPlus cMinus : ℝ)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ *
      |normGradSqFun (g t) (fun y => u t y + v t y) x - cPlus|
      ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hB : (∫ t in s..d, ∫ x, (T - t)⁻¹ *
      |normGradSqFun (g t) (fun y => u t y - v t y) x - cMinus|
      ∂conjugateKernelMeasure g K T p t) ≤ B) :
    let F := fun t => ∫ x,
      |(g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (v t) x) - (cPlus - cMinus) / 4|
      ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ (T - s) * ((A + B) / 4) := by
  let F := fun t => ∫ x,
    |(g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) (v t) x) - (cPlus - cMinus) / 4|
    ∂conjugateKernelMeasure g K T p t
  obtain ⟨hwi, hwb⟩ := weighted_gradient_inner_fluctuation_integrable_and_le_of_sum_sub
    hK hg has hsd hdT hTb p u v hu hv cPlus cMinus hA hB
  simp only [integral_const_mul] at hwi hwb
  have hiw : IntervalIntegrable (fun t => (T - t)⁻¹ * F t) volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hwi
  have hi : IntervalIntegrable F volume s d :=
    intervalIntegral.intervalIntegrable_of_inv_pow_weight hsd hdT 1
      (by simpa only [pow_one] using hiw)
  have hb := intervalIntegral.integral_le_pow_mul_inv_pow_weight hsd hdT le_rfl hi
    (fun t _ => integral_nonneg (fun x => abs_nonneg _)) 1
  simp only [pow_one] at hb
  exact ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mp hi,
    hb.trans (mul_le_mul_of_nonneg_left hwb (sub_nonneg.mpr (hsd.trans hdT.le)))⟩

end RicciFlow.Analysis.Heat.Evolving
