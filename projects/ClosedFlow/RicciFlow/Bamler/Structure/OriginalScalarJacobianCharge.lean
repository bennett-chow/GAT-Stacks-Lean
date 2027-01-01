/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OrderedTwoJacobianError
import RicciFlow.Bamler.Structure.OriginalMacroScalarWeightedEnergy
import RicciFlow.Bamler.Structure.MacroJacobianTimeCutoff
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # The actual original-row scalar Jacobian charge

Literal staticity gives small unweighted scalar square; original improved
energy controls the exponential weight and weighted scalar square. Splitting
controls the actual ordered Jacobian defect. Their two Cauchy estimates
produce the scalar contribution without a supplied scalar-charge budget.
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

/-- The scalar part of the ordinary slicing charge tends to zero with
splitting/static error and regularization, on the same original source,
metric, kernel, pole and fixed macroscopic band. -/
theorem ClosedUnitRicciSource.original_scalar_jacobian_charge_le
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α β : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (hα : α ∈ Icc (0 : ℝ) (1 / 30720)) (hβ : 0 ≤ β) :
    let g := X.data.S.base.metric
    let f := fun t => kernelPotential g X.kernel t 0 X.data.basepoint
    let ν := fun t => conjugateKernelMeasure g X.kernel 0 X.data.basepoint t
    let U := regularizedOrderedTwoJacobian g y β
    IntegrableOn (fun t => ∫ x, |metricScalarAt (g t) x| * U t x *
      Real.exp (α * f t x) ∂ν t) (Icc (-4 : ℝ) (-1 / 2)) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, |metricScalarAt (g t) x| * U t x *
        Real.exp (α * f t x) ∂ν t) ≤
      (Real.sqrt (4 * δ) +
        Real.sqrt ((7 / 2 : ℝ) * (1458 * Real.sqrt (36 * δ) + 2 * β ^ 2))) *
        Real.sqrt (macroAdjointL2Constant A 0) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 X.data.basepoint t
  let f := fun t => kernelPotential g K t 0 X.data.basepoint
  let R := fun t x => metricScalarAt (g t) x
  let U := regularizedOrderedTwoJacobian g y β
  let w := fun t x => Real.exp (α * f t x)
  let V := fun t x => R t x * w t x
  let F := fun t x => |R t x| * U t x * w t x
  let P := 1458 * Real.sqrt (36 * δ) + 2 * β ^ 2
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
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hg0 : LocallySmoothOn g (Icc a 0) := hg
  have hUc := regularizedOrderedTwoJacobian_continuousOn g y
    (hg0.mono hDtime) hys β
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hbefore Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry R) (D ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hwc : ContinuousOn (Function.uncurry w) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul α)
  have hVc : ContinuousOn (Function.uncurry V) (D ×ˢ univ) :=
    (hRc.mul hwc).congr (fun _ _ => rfl)
  have hFc : ContinuousOn (Function.uncurry F) (D ×ˢ univ) :=
    ((hRc.abs.mul hUc).mul hwc).congr (fun _ _ => rfl)
  have hUdc : ContinuousOn (Function.uncurry (fun t x => U t x - 1)) (D ×ˢ univ) :=
    (hUc.sub (continuousOn_const (c := (1 : ℝ)))).congr (fun _ _ => rfl)
  have hcs0 := abs_product_time_integrable_and_le_sqrt_energies hK hg ha4
    (by norm_num : (-4 : ℝ) ≤ -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0)
    le_rfl X.data.basepoint R w hRc hwc
  have hcs1 := abs_product_time_integrable_and_le_sqrt_energies hK hg ha4
    (by norm_num : (-4 : ℝ) ≤ -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0)
    le_rfl X.data.basepoint (fun t x => U t x - 1) V hUdc hVc
  have hFmean := hK.continuousOn_conjugate_moving_integral hg
    (by linarith only [ha4] : a < 0) le_rfl X.data.basepoint hDtime F hFc
  have hUmean := hK.continuousOn_conjugate_moving_integral hg
    (by linarith only [ha4] : a < 0) le_rfl X.data.basepoint hDtime
    (fun t x => (U t x - 1) ^ 2) ((hUdc.pow 2).congr (fun _ _ => rfl))
  have hprofile (t : ℝ) (ht : t ∈ D) : (∫ x, (U t x - 1) ^ 2 ∂ν t) ≤ P := by
    have hh := hy.integral_regularized_ordered_two_jacobian_error_sq_le
      X.data.isSolution hK hg ha' le_rfl
      (fun s hs => hJ' ⟨ha'.trans hs.1.le, hs.2.le⟩)
      (fun s hs => X.domain.regular_subset (hJ' ⟨ha'.trans hs.1,
        hs.2.trans (by simp [splittingEnd]; linarith only [hδ.1])⟩))
      hδ.1 (by norm_num : (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2))
      (by norm_num; exact hδ.2 : δ ≤ (1 / 4 : ℝ) ^ 2 / 32)
      (by norm_num : (0 : ℝ) < 1)
      (by simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub];
          constructor <;> linarith only [ht.1, ht.2] :
        t ∈ Icc (splittingStart 0 (1 / 4) 1) (splittingEnd 0 (1 / 4) 1)) hβ
    change (∫ x, (U t x - 1) ^ 2 ∂ν t) ≤ _ at hh
    apply hh.trans_eq
    dsimp only [P]
    norm_num only [show (9 : ℝ) * δ / (1 / 4) = 36 * δ by ring,
      show ((1 / 4 : ℝ)⁻¹) = (4 : ℝ) by norm_num, Real.rpow_ofNat]
    ring
  have hUtotal : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (U t x - 1) ^ 2 ∂ν t) ≤
      (7 / 2 : ℝ) * P := by
    have hh := intervalIntegral.integral_mono_on (μ := volume)
      (by norm_num : (-4 : ℝ) ≤ -1 / 2)
      (hUmean.intervalIntegrable_of_Icc (by norm_num)) intervalIntegrable_const hprofile
    rw [intervalIntegral.integral_const] at hh
    simpa only [smul_eq_mul, show (-1 / 2 : ℝ) - -4 = 7 / 2 by norm_num] using hh
  have hδ8 : δ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hδ.1, hδ.2.trans (by norm_num)⟩
  have hR2 := X.original_macro_scalar_square_integrable_and_le
    hdim htime hδ8 ha hJ hstatic
  have hweighted := X.original_macro_weighted_scalar_and_exponential_l2
    hdim A htime hδ8 ha hJ hN hstatic hα
  have hw2 (t : ℝ) (x : X.data.M) : w t x ^ 2 = Real.exp (2 * α * f t x) := by
    dsimp only [w]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hV2 (t : ℝ) (x : X.data.M) : V t x ^ 2 =
      R t x ^ 2 * Real.exp (2 * α * f t x) := by
    dsimp only [V]
    rw [mul_pow, hw2]
  have h0bound : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, |R t x * w t x| ∂ν t) ≤
      Real.sqrt (4 * δ) * Real.sqrt (macroAdjointL2Constant A 0) := by
    apply hcs0.2.trans
    apply mul_le_mul (Real.sqrt_le_sqrt hR2.2) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    simpa only [hw2] using hweighted.2.2
  have h1bound : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, |(U t x - 1) * V t x| ∂ν t) ≤
      Real.sqrt ((7 / 2 : ℝ) * P) * Real.sqrt (macroAdjointL2Constant A 0) := by
    apply hcs1.2.trans
    apply mul_le_mul (Real.sqrt_le_sqrt hUtotal) _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    simpa only [hV2] using hweighted.1.2
  have hspace (t : ℝ) (ht : t ∈ D) : (∫ x, F t x ∂ν t) ≤
      (∫ x, |R t x * w t x| ∂ν t) + ∫ x, |(U t x - 1) * V t x| ∂ν t := by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hDtime ht).1 (hDtime ht).2 le_rfl X.data.basepoint
    have hiF := (continuousOn_univ.mp (hFc.uncurry_left t ht)).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hi0 : Integrable (fun x => |R t x * w t x|) (ν t) := by
      simpa only [Pi.mul_apply] using
        ((continuousOn_univ.mp (hRc.uncurry_left t ht)).mul
          (continuousOn_univ.mp (hwc.uncurry_left t ht))).abs.integrable_of_hasCompactSupport
          (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hi1 : Integrable (fun x => |(U t x - 1) * V t x|) (ν t) := by
      simpa only [Pi.mul_apply] using
        ((continuousOn_univ.mp (hUdc.uncurry_left t ht)).mul
          (continuousOn_univ.mp (hVc.uncurry_left t ht))).abs.integrable_of_hasCompactSupport
          (μ := ν t) (HasCompactSupport.of_compactSpace _)
    rw [← integral_add hi0 hi1]
    apply integral_mono hiF (hi0.add hi1)
    intro x
    have hdiff := le_abs_self (U t x - 1)
    have hw0 : 0 ≤ w t x := Real.exp_nonneg _
    have hmul := mul_nonneg (abs_nonneg (R t x)) hw0
    have hh := mul_le_mul_of_nonneg_left hdiff hmul
    change |R t x| * U t x * w t x ≤
      |R t x * w t x| + |(U t x - 1) * (R t x * w t x)|
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0]
    nlinarith only [hh]
  have hi0 : IntervalIntegrable (fun t => ∫ x, |R t x * w t x| ∂ν t)
      volume (-4) (-1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hcs0.1
  have hi1 : IntervalIntegrable (fun t => ∫ x, |(U t x - 1) * V t x| ∂ν t)
      volume (-4) (-1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hcs1.1
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (hFmean.intervalIntegrable_of_Icc (by norm_num)) (hi0.add hi1) hspace
  rw [intervalIntegral.integral_add hi0 hi1] at hmono
  refine ⟨hFmean.integrableOn_Icc, ?_⟩
  change (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, F t x ∂ν t) ≤ _
  have hh := hmono.trans (add_le_add h0bound h1bound)
  simpa only [P, ← add_mul] using hh
end RicciFlow.Bamler.Structure
