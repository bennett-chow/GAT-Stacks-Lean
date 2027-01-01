/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.RegularizedJacobianError
import RicciFlow.Bamler.Structure.OriginalMacroAdjointL2
import RicciFlow.Bamler.Structure.MacroJacobianTimeCutoff
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Original-row signed Jacobian adjoint pairing

The actual strong test supplies the smooth-Jacobian error and the original
unit entropy/static tests supply the coefficient energy. There is no
caller-supplied defect, weighted energy or pairing estimate.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff Matrix
universe u
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance (X : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin 4))) :
    MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin 4))) :
    BorelSpace X.data.M := ⟨rfl⟩

/-- A concrete quantitative vanishing bound for the actual regularized
Jacobian's adjoint pairing on an original closed four-dimensional row.
The original map, kernel, flow, time domain and pole are retained. -/
theorem ClosedUnitRicciSource.original_regularized_jacobian_adjoint_pairing_le
    (A : ℝ) (X : ClosedUnitRicciSource.{u} (EuclideanSpace ℝ (Fin 4)))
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
    let U := fun t x => Real.sqrt
      ((spatialTwoScalarGram (g t) (y 0 t) (y 1 t) x).det + β ^ 2)
    let B := fourDimensionalMacroAdjointCoefficient
      g X.kernel X.data.basepoint macroJacobianTimeCutoff α
    IntegrableOn (fun t => ∫ x, |(U t x - 1) * B t x * Real.exp (α * f t x)| ∂ν t)
      (Icc (-4 : ℝ) (-1 / 2)) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2),
        ∫ x, |(U t x - 1) * B t x * Real.exp (α * f t x)| ∂ν t) ≤
        Real.sqrt ((7 / 2 : ℝ) * (1458 * Real.sqrt (36 * δ) + 2 * β ^ 2)) *
          Real.sqrt (macroAdjointL2Constant A (3 * timeCutoffDerivConstant)) := by
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) := ⟨by simp⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 X.data.basepoint t
  let f := fun t => kernelPotential g K t 0 X.data.basepoint
  let U := fun t x => Real.sqrt
    ((spatialTwoScalarGram (g t) (y 0 t) (y 1 t) x).det + β ^ 2)
  let B := fourDimensionalMacroAdjointCoefficient g K X.data.basepoint macroJacobianTimeCutoff α
  let V := fun t x => B t x * Real.exp (α * f t x)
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
  have htimeD : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha4, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht =>
    ⟨(htimeD ht).1, by linarith only [ht.2]⟩
  have hsub : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ.2]
  have hmetric := hg.contMDiffOn.mono (prod_mono htimeD Subset.rfl)
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hsub Subset.rfl)
  have hpair (i j : Fin 2) :=
    (gradient_pairing_contMDiffOn_family g hmetric (y i) (y j) (hys i) (hys j)).continuousOn
  have hUc : ContinuousOn (Function.uncurry U) (D ×ˢ univ) := by
    have hdet := ((hpair 0 0).mul (hpair 1 1)).sub ((hpair 0 1).mul (hpair 1 0))
    apply (hdet.add (continuousOn_const (c := β ^ 2))).sqrt.congr
    intro z _hz
    change U z.1 z.2 = _
    simp only [U, spatialTwoScalarGram, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hbefore Subset.rfl)
  have hq : ContinuousOn (fun z : ℝ × X.data.M =>
      normGradSqFun (g z.1) (f z.1) z.2) (D ×ˢ univ) := by
    simpa only [normGradSqFun, gradient_eq_gradFun] using
      (contMDiffOn_gradient_energy_of_joint_metric_within_normed
        g (u := f) hmetric hf).continuousOn
  have hR := (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hτ : ContinuousOn (fun z : ℝ × X.data.M => -z.1) (D ×ˢ univ) :=
    continuous_fst.neg.continuousOn
  have hτne : ∀ z ∈ D ×ˢ (univ : Set X.data.M), (-z.1) ≠ 0 := by
    intro z hz
    have hh := hz.1.2
    linarith only [hh]
  have hfrac : ContinuousOn (fun z : ℝ × X.data.M => 2 / (-z.1)) (D ×ˢ univ) :=
    continuousOn_const.div hτ hτne
  have hχ := macroJacobianTimeCutoff_contDiff
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => macroJacobianTimeCutoff z.1)
      (D ×ˢ univ) := (hχ.continuous.comp continuous_fst).continuousOn
  have hχdc : ContinuousOn (fun z : ℝ × X.data.M => deriv macroJacobianTimeCutoff z.1)
      (D ×ˢ univ) := ((hχ.continuous_deriv (by simp)).comp continuous_fst).continuousOn
  have hBc : ContinuousOn (Function.uncurry B) (D ×ˢ univ) := by
    exact (hχdc.add (hχc.mul ((continuousOn_const.mul (hfrac.sub hR)).add
      (continuousOn_const.mul hq)))).congr (fun _ _ => rfl)
  have hVc : ContinuousOn (Function.uncurry V) (D ×ˢ univ) :=
    hBc.mul (Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul α))
  have hUdefectC : ContinuousOn (Function.uncurry (fun t x => U t x - 1))
      (D ×ˢ univ) :=
    (hUc.sub (continuousOn_const (c := (1 : ℝ)))).congr (fun _ _ => rfl)
  have hUerrorC : ContinuousOn (Function.uncurry (fun t x => (U t x - 1) ^ 2))
      (D ×ˢ univ) := (hUdefectC.pow 2).congr (fun _ _ => rfl)
  have hcs := abs_product_time_integrable_and_le_sqrt_energies hK hg
    ha4 (by norm_num : (-4 : ℝ) ≤ -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0)
    le_rfl X.data.basepoint (fun t x => U t x - 1) V
    hUdefectC hVc
  have hUmean := hK.continuousOn_conjugate_moving_integral hg
    (by linarith only [ha4] : a < 0) le_rfl X.data.basepoint htimeD
    (fun t x => (U t x - 1) ^ 2) hUerrorC
  have hprofile (t : ℝ) (ht : t ∈ D) : (∫ x, (U t x - 1) ^ 2 ∂ν t) ≤ P := by
    have hh := hy.integral_regularized_two_coordinate_jacobian_error_sq_le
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
  have hL2 := X.original_macro_adjoint_coefficient_l2 (by simp) A
    (3 * timeCutoffDerivConstant) htime
    (show δ ∈ Ioc (0 : ℝ) (1 / 8) from ⟨hδ.1, hδ.2.trans (by norm_num)⟩)
    ha hJ hN hstatic hα macroJacobianTimeCutoff hχ
    (fun t _ => macroJacobianTimeCutoff_mem_Icc t)
    (fun t _ => abs_deriv_macroJacobianTimeCutoff_le t)
  have hV2 : (fun t => ∫ x, V t x ^ 2 ∂ν t) =
      (fun t => ∫ x, B t x ^ 2 * Real.exp (2 * α * f t x) ∂ν t) := by
    funext t
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [V]
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hVtotal : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, V t x ^ 2 ∂ν t) ≤
      macroAdjointL2Constant A (3 * timeCutoffDerivConstant) := by
    have heq := congrArg (fun z : ℝ → ℝ => ∫ t in (-4 : ℝ)..(-1 / 2), z t) hV2
    exact heq.le.trans hL2.2
  have hbound := mul_le_mul (Real.sqrt_le_sqrt hUtotal) (Real.sqrt_le_sqrt hVtotal)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨?_, ?_⟩
  · simpa only [V, mul_assoc] using hcs.1
  · simpa only [V, mul_assoc] using hcs.2.trans hbound
end RicciFlow.Bamler.Structure
