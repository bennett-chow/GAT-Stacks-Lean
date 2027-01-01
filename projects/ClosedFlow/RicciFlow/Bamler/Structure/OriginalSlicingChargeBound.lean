/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OrderedTwoJacobianError
import RicciFlow.Bamler.Structure.OrderedJacobianAdjointPairing
import RicciFlow.Bamler.Structure.OriginalScalarJacobianCharge
import RicciFlow.Bamler.Structure.OriginalGradientAdjointPairing
import RicciFlow.Bamler.Structure.OriginalMacroHessianCharge
import RicciFlow.Bamler.Entropy.CutoffHeatChargeIdentity
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingCharge
import RicciFlow.Bamler.Structure.MacroJacobianTimeCutoff
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # A derived common original-row slicing charge bound

The scalar term and BOTH differential prefixes use one fixed macroscopic
band. All smallness is derived from the actual original strong splitting,
unit entropy and literal staticity. The regularization remains positive at
critical points; the bound is uniform as it decreases to zero.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Parabolic.Energy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Parabolic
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

/-- The nonnegative common original-row charge has a quantitative
vanishing weighted mass. No scalar, Hessian, heat-defect or charge budget
is a supplier premise. All derivatives use the fixed band [-4,-1/2]. -/
theorem ClosedUnitRicciSource.original_slicing_charge_integrable_and_le
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α β : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (hα : α ∈ Icc (0 : ℝ) (1 / 30720)) (hβ : 0 < β) :
    let g := X.data.S.base.metric
    let f := fun t => kernelPotential g X.kernel t 0 X.data.basepoint
    let ν := fun t => conjugateKernelMeasure g X.kernel 0 X.data.basepoint t
    (∀ t ∈ Icc (-4 : ℝ) (-1 / 2), ∀ x, 0 ≤ twoCoordinateSlicingCharge g y β t x) ∧
      IntegrableOn (fun t => ∫ x, macroJacobianTimeCutoff t *
        twoCoordinateSlicingCharge g y β t x * Real.exp (α * f t x) ∂ν t)
        (Icc (-4 : ℝ) (-1 / 2)) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, macroJacobianTimeCutoff t *
        twoCoordinateSlicingCharge g y β t x * Real.exp (α * f t x) ∂ν t) ≤
        4 * Real.sqrt (8 * δ) * Real.sqrt (385 * Real.sqrt (Real.exp 44)) +
        2 * Real.sqrt ((7 / 2 : ℝ) * (1458 * Real.sqrt (36 * δ) + 2 * β ^ 2)) *
          Real.sqrt (macroAdjointL2Constant A (3 * timeCutoffDerivConstant)) +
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
  let w := fun t x => Real.exp (α * f t x)
  let χ := macroJacobianTimeCutoff
  let U1 := regularizedGradientLength g (y 0) β
  let U2 := regularizedOrderedTwoJacobian g y β
  let H := fun i t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let HS := fun t x => H 0 t x + H 1 t x
  let Q1 := orderedOneJacobianHeatCharge g (y 0) (-4) (-1 / 2) β
  let Q2 := orderedTwoJacobianHeatCharge g y (-4) (-1 / 2) β
  let SC := fun t x => |metricScalarAt (g t) x| * U2 t x
  let B := fourDimensionalMacroAdjointCoefficient g K X.data.basepoint χ α
  let P1 := fun t x => (U1 t x - 1) * B t x * w t x
  let P2 := fun t x => (U2 t x - 1) * B t x * w t x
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
  have hheat (i : Fin 2) (t : ℝ) (ht : t ∈ D) (x : X.data.M) :
      HasDerivWithinAt (fun r => y i r x)
        (laplacian (LeviCivita (g t)) (g t) (y i t) x) D t :=
    (hy.heat i t (hsub ht) x).mono hsub
  have hg0 : LocallySmoothOn g (Icc a 0) := hg
  have hU1 := regularizedGradientLength_contMDiffOn g (y 0)
    (hg0.mono hDtime) (hys 0) hβ
  have hU2 := regularizedOrderedTwoJacobian_contMDiffOn g y
    (hg0.mono hDtime) hys hβ
  have hHc (i : Fin 2) : ContinuousOn (Function.uncurry (H i)) (D ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc (by norm_num))
      hmetric (X.data.isSolution.smoothMetric.metricTensor_cont.mono
        (hDtime.trans (hJ'.trans X.domain.regular_subset))) (y i) (hys i)
  have hHSc : ContinuousOn (Function.uncurry HS) (D ×ˢ univ) :=
    ((hHc 0).add (hHc 1)).congr (fun _ _ => rfl)
  have hR1c := (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc (by norm_num))
    hmetric hU1).continuousOn
  have hR2c := (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc (by norm_num))
    hmetric hU2).continuousOn
  have hQ1c : ContinuousOn (Function.uncurry Q1) (D ×ˢ univ) :=
    hR1c.neg.congr (fun _ _ => rfl)
  have hQ2c : ContinuousOn (Function.uncurry Q2) (D ×ˢ univ) :=
    (((continuousOn_const (c := (2 : ℝ))).mul hHSc).sub hR2c).congr (fun _ _ => rfl)
  have hRc := (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hSCc : ContinuousOn (Function.uncurry SC) (D ×ˢ univ) :=
    (hRc.abs.mul hU2.continuousOn).congr (fun _ _ => rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).continuousOn.mono
    (prod_mono hbefore Subset.rfl)
  have hwc : ContinuousOn (Function.uncurry w) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.const_mul α)
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => χ z.1) (D ×ˢ univ) :=
    (macroJacobianTimeCutoff_contDiff.continuous.comp continuous_fst).continuousOn
  have hweightedC (V : ℝ → X.data.M → ℝ)
      (hVc : ContinuousOn (Function.uncurry V) (D ×ˢ univ)) :
      ContinuousOn (Function.uncurry (fun t x => χ t * V t x * w t x)) (D ×ˢ univ) :=
    ((hχc.mul hVc).mul hwc).congr (fun _ _ => rfl)
  have hmean (V : ℝ → X.data.M → ℝ)
      (hVc : ContinuousOn (Function.uncurry V) (D ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, χ t * V t x * w t x ∂ν t) D := by
    exact hK.continuousOn_conjugate_moving_integral hg
      (by linarith only [ha4] : a < 0) le_rfl X.data.basepoint hDtime
      (fun t x => χ t * V t x * w t x) (hweightedC V hVc)
  have hchi0 : χ (-4) = 0 := macroJacobianTimeCutoff_eq_zero_of_outside (Or.inl le_rfl)
  have hchi1 : χ (-1 / 2) = 0 := macroJacobianTimeCutoff_eq_zero_of_outside (Or.inr le_rfl)
  have hftc1 := integral_cutoff_heat_charge_eq_source_add_adjoint_pairing
    S X.data.isSolution (Ioo_subset_Icc_self.trans hJ') hg hK ha4
    (by norm_num : (-4 : ℝ) < -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0)
    le_rfl X.data.basepoint α 0 U1 (fun _ _ => 0) hU1 continuousOn_const
    χ macroJacobianTimeCutoff_contDiff hchi0 hchi1
  have hftc2 := integral_cutoff_heat_charge_eq_source_add_adjoint_pairing
    S X.data.isSolution (Ioo_subset_Icc_self.trans hJ') hg hK ha4
    (by norm_num : (-4 : ℝ) < -1 / 2) (by norm_num : (-1 / 2 : ℝ) < 0)
    le_rfl X.data.basepoint α 2 U2 HS hU2 hHSc
    χ macroJacobianTimeCutoff_contDiff hchi0 hchi1
  have hftc1eq : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * Q1 t x * w t x ∂ν t) =
      ∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, P1 t x ∂ν t := by
    simpa only [hdim, Nat.cast_ofNat, zero_sub, div_mul_eq_div_div,
      show (4 : ℝ) / 2 = 2 by norm_num, zero_mul, sub_zero, zero_sub, zero_add,
      Q1, orderedOneJacobianHeatCharge, U1, P1, B, fourDimensionalMacroAdjointCoefficient,
      w, sliceLaplacian] using hftc1.2
  have hftc2eq : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * Q2 t x * w t x ∂ν t) =
      2 * (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * HS t x * w t x ∂ν t) +
        ∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, P2 t x ∂ν t := by
    simpa only [hdim, Nat.cast_ofNat, zero_sub, div_mul_eq_div_div,
      show (4 : ℝ) / 2 = 2 by norm_num,
      Q2, orderedTwoJacobianHeatCharge, orderedTwoJacobianHeatResidual,
      HS, H, U2, P2, B, fourDimensionalMacroAdjointCoefficient,
      w, sliceLaplacian] using hftc2.2
  have hpair1 := X.original_gradient_length_adjoint_pairing_le
    hdim A htime hδ ha hJ hN hstatic y hy hα hβ.le
  have hpair2 := X.original_ordered_jacobian_adjoint_pairing_le
    hdim A htime hδ ha hJ hN hstatic y hy hα hβ.le
  have hp1i : IntervalIntegrable (fun t => ∫ x, P1 t x ∂ν t) volume (-4) (-1 / 2) := by
    have hh := (integral_cutoff_heat_residual_eq_neg_adjoint_pairing S X.data.isSolution
      (Ioo_subset_Icc_self.trans hJ') hg hK ha4 (by norm_num) (by norm_num)
      le_rfl X.data.basepoint α U1 hU1 χ macroJacobianTimeCutoff_contDiff hchi0 hchi1).2.1
    simpa only [hdim, Nat.cast_ofNat, zero_sub, div_mul_eq_div_div,
      show (4 : ℝ) / 2 = 2 by norm_num, P1, B, fourDimensionalMacroAdjointCoefficient, w] using hh
  have hp2i : IntervalIntegrable (fun t => ∫ x, P2 t x ∂ν t) volume (-4) (-1 / 2) := by
    have hh := (integral_cutoff_heat_residual_eq_neg_adjoint_pairing S X.data.isSolution
      (Ioo_subset_Icc_self.trans hJ') hg hK ha4 (by norm_num) (by norm_num)
      le_rfl X.data.basepoint α U2 hU2 χ macroJacobianTimeCutoff_contDiff hchi0 hchi1).2.1
    simpa only [hdim, Nat.cast_ofNat, zero_sub, div_mul_eq_div_div,
      show (4 : ℝ) / 2 = 2 by norm_num, P2, B, fourDimensionalMacroAdjointCoefficient, w] using hh
  have hpairBound (P : ℝ → X.data.M → ℝ)
      (hPi : IntervalIntegrable (fun t => ∫ x, P t x ∂ν t) volume (-4) (-1 / 2))
      (hPabs : IntegrableOn (fun t => ∫ x, |P t x| ∂ν t) D) :
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, P t x ∂ν t) ≤
        ∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, |P t x| ∂ν t := by
    apply intervalIntegral.integral_mono_on (by norm_num) hPi
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hPabs)
    intro t _ht
    exact (le_abs_self _).trans MeasureTheory.abs_integral_le_integral_abs
  have hp1 := (hpairBound P1 hp1i hpair1.1).trans hpair1.2
  have hp2 := (hpairBound P2 hp2i hpair2.1).trans hpair2.2
  have hh0 := X.original_macro_cutoff_hessian_energy_le hdim htime hδ ha hJ y hy hα 0
  have hh1 := X.original_macro_cutoff_hessian_energy_le hdim htime hδ ha hJ y hy hα 1
  have hscalar := X.original_scalar_jacobian_charge_le
    hdim A htime hδ ha hJ hN hstatic y hy hα hβ.le
  have hlinear (V W : ℝ → X.data.M → ℝ)
      (hVc : ContinuousOn (Function.uncurry V) (D ×ˢ univ))
      (hWc : ContinuousOn (Function.uncurry W) (D ×ˢ univ)) :
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * (V t x + W t x) * w t x ∂ν t) =
        (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * V t x * w t x ∂ν t) +
        ∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * W t x * w t x ∂ν t := by
    rw [← intervalIntegral.integral_add
      ((hmean V hVc).intervalIntegrable_of_Icc (by norm_num))
      ((hmean W hWc).intervalIntegrable_of_Icc (by norm_num))]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ D := by simpa only [uIcc_of_le (by norm_num : (-4 : ℝ) ≤ -1 / 2)] using ht
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hDtime ht').1 (hDtime ht').2 le_rfl X.data.basepoint
    have hiV : Integrable (fun x => χ t * V t x * w t x) (ν t) :=
      (continuousOn_univ.mp ((hweightedC V hVc).uncurry_left t ht')).integrable_of_hasCompactSupport
        (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hiW : Integrable (fun x => χ t * W t x * w t x) (ν t) :=
      (continuousOn_univ.mp ((hweightedC W hWc).uncurry_left t ht')).integrable_of_hasCompactSupport
        (μ := ν t) (HasCompactSupport.of_compactSpace _)
    change (∫ x, χ t * (V t x + W t x) * w t x ∂ν t) =
      (∫ x, χ t * V t x * w t x ∂ν t) + ∫ x, χ t * W t x * w t x ∂ν t
    rw [← integral_add hiV hiW]
    apply integral_congr_ae
    filter_upwards [] with x
    change χ t * (V t x + W t x) * w t x =
      χ t * V t x * w t x + χ t * W t x * w t x
    ring
  have hHSbound : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * HS t x * w t x ∂ν t) ≤
      2 * (Real.sqrt (8 * δ) * Real.sqrt (385 * Real.sqrt (Real.exp 44))) := by
    rw [hlinear (H 0) (H 1) (hHc 0) (hHc 1)]
    exact (add_le_add hh0.2 hh1.2).trans_eq (by ring)
  have hscalarcut : (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * SC t x * w t x ∂ν t) ≤
      ∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, SC t x * w t x ∂ν t := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hmean SC hSCc).intervalIntegrable_of_Icc (by norm_num))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hscalar.1)
    intro t ht
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hDtime ht).1 (hDtime ht).2 le_rfl X.data.basepoint
    have hiL : Integrable (fun x => χ t * SC t x * w t x) (ν t) :=
      (continuousOn_univ.mp
        ((hweightedC SC hSCc).uncurry_left t ht)).integrable_of_hasCompactSupport
        (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hSCwc : ContinuousOn (Function.uncurry (fun t x => SC t x * w t x))
        (D ×ˢ univ) := (hSCc.mul hwc).congr (fun _ _ => rfl)
    have hiR : Integrable (fun x => SC t x * w t x) (ν t) :=
      (continuousOn_univ.mp (hSCwc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (μ := ν t) (HasCompactSupport.of_compactSpace _)
    apply integral_mono hiL hiR
    intro x
    have hSc0 : 0 ≤ SC t x := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hmul0 : 0 ≤ SC t x * w t x := mul_nonneg hSc0 (Real.exp_nonneg (α * f t x))
    have hh := mul_le_mul_of_nonneg_right (macroJacobianTimeCutoff_mem_Icc t).2 hmul0
    change χ t * SC t x * w t x ≤ SC t x * w t x
    simpa only [one_mul, mul_assoc] using hh
  have hchargeC : ContinuousOn (Function.uncurry (twoCoordinateSlicingCharge g y β))
      (D ×ˢ univ) := ((hSCc.add hQ1c).add hQ2c).congr (fun _ _ => rfl)
  have hfullEq :
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * twoCoordinateSlicingCharge g y β t x * w t x ∂ν t) =
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * SC t x * w t x ∂ν t) +
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * Q1 t x * w t x ∂ν t) +
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * Q2 t x * w t x ∂ν t) := by
    have hfirst := hlinear SC Q1 hSCc hQ1c
    have hsecond := hlinear (fun t x => SC t x + Q1 t x) Q2
      ((hSCc.add hQ1c).congr (fun _ _ => rfl)) hQ2c
    exact hsecond.trans (congrArg (fun r : ℝ => r +
      ∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t * Q2 t x * w t x ∂ν t) hfirst)
  refine ⟨?_, (hmean _ hchargeC).integrableOn_Icc, ?_⟩
  · intro t ht x
    exact twoCoordinateSlicingCharge_nonneg X.data.isSolution y
      (hDtime.trans hJ') hys hheat hβ t ht x
  · change (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, χ t *
      twoCoordinateSlicingCharge g y β t x * w t x ∂ν t) ≤ _
    rw [hfullEq, hftc1eq, hftc2eq]
    have hs := hscalarcut.trans hscalar.2
    nlinarith only [hs, hp1, hp2, hHSbound]
end RicciFlow.Bamler.Structure
