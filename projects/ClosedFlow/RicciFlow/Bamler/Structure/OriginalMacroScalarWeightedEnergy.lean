/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalMacroScalarSquare
import RicciFlow.Bamler.Structure.OriginalMacroAdjointL2
import RicciFlow.Bamler.Structure.MacroJacobianTimeCutoff
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy

/-! # Actual scalar and exponential components of the macro energy

The original entropy and staticity produce the complete improved energy.
Its nonnegative summands control the scalar square and exponential weight
on the fixed band, with the same source and kernel.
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

/-- Two actual components of the original improved energy are bounded by
one source-independent constant fixed by the original unit entropy budget.
The complete improved-energy budget is derived, not assumed. -/
theorem ClosedUnitRicciSource.original_macro_weighted_scalar_and_exponential_l2
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ α : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 8))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (hα : α ∈ Icc (0 : ℝ) (1 / 30720)) :
    let g := X.data.S.base.metric
    let f := fun t => kernelPotential g X.kernel t 0 X.data.basepoint
    let ν := fun t => conjugateKernelMeasure g X.kernel 0 X.data.basepoint t
    (IntervalIntegrable (fun t => ∫ x, (metricScalarAt (g t) x) ^ 2 *
        Real.exp (2 * α * f t x) ∂ν t) volume (-4) (-1 / 2) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, (metricScalarAt (g t) x) ^ 2 *
        Real.exp (2 * α * f t x) ∂ν t) ≤ macroAdjointL2Constant A 0) ∧
    (IntervalIntegrable (fun t => ∫ x, Real.exp (2 * α * f t x) ∂ν t)
        volume (-4) (-1 / 2) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, Real.exp (2 * α * f t x) ∂ν t) ≤
        macroAdjointL2Constant A 0) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let ν := fun t => conjugateKernelMeasure g K 0 X.data.basepoint t
  let f := fun t => kernelPotential g K t 0 X.data.basepoint
  let q := fun t => normGradSqFun (g t) (f t)
  let e := fun t x => Real.exp (2 * α * f t x)
  let Edens := fun t x => ((-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
    (-t) * normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x) + q t x +
    (-t) * q t x ^ 2 + (1 / (-t)) * Real.exp (α * f t x) + 1 / (-t)) * e t x
  let F := fun t => ∫ x, Edens t x ∂ν t
  let C1 := improvedL2TimeConstant 4 (A + 2 * Real.log 36) * |Real.log (1 / 10)|
  have hbudget := X.original_macro_adjoint_energy_integrable_and_le
    hdim A htime hδ ha hJ hN hstatic hα
  change IntervalIntegrable F volume (-22 / 5) (-2 / 5) ∧
    (∫ t in (-22 / 5)..(-2 / 5), F t) ≤ C1 at hbudget
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hK : IsEvolvingHeatKernel g a 0 K := by
    simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hDtime : D ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [ha8, ht.1], by linarith only [ht.2]⟩
  have hbefore : D ⊆ Ico a 0 := fun t ht => ⟨(hDtime ht).1, by linarith only [ht.2]⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono hDtime Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hbefore Subset.rfl)
  have hRc : ContinuousOn (Function.uncurry (fun t x => metricScalarAt (g t) x))
      (D ×ˢ univ) := (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hec : ContinuousOn (Function.uncurry e) (D ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul (2 * α))
  have hFbig : IntegrableOn F (Icc (-22 / 5 : ℝ) (-2 / 5)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hbudget.1
  have hFsmall : IntervalIntegrable F volume (-4) (-1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (hFbig.mono_set (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hFnonneg : 0 ≤ᵐ[volume.restrict (Ioc (-22 / 5 : ℝ) (-2 / 5))] F := by
    change ∀ᵐ t ∂volume.restrict (Ioc (-22 / 5 : ℝ) (-2 / 5)), 0 ≤ F t
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [] with t
    intro ht
    apply integral_nonneg
    intro x
    have hτ : 0 ≤ -t := by linarith only [ht.2]
    have hA := normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x)
    have hH := normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (f t) x)
    have hQ := normGradSqFun_nonneg (g t) (f t) x
    dsimp only [Edens, e, q]
    positivity
  have hFbound := (intervalIntegral.integral_mono_interval
    (by norm_num : (-22 / 5 : ℝ) ≤ -4) (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    (by norm_num : (-1 / 2 : ℝ) ≤ -2 / 5) hFnonneg hbudget.1).trans hbudget.2
  have hcomponent (L : ℝ → X.data.M → ℝ)
      (hLc : ContinuousOn (Function.uncurry L) (D ×ˢ univ))
      (hpoint : ∀ t ∈ D, ∀ x, L t x ≤ 8 * Edens t x) :
      IntervalIntegrable (fun t => ∫ x, L t x ∂ν t) volume (-4) (-1 / 2) ∧
        (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, L t x ∂ν t) ≤
          macroAdjointL2Constant A 0 := by
    have hmean := hK.continuousOn_conjugate_moving_integral hg
      (by linarith only [ha8] : a < 0) le_rfl X.data.basepoint hDtime L hLc
    have hspace (t : ℝ) (ht : t ∈ D) : (∫ x, L t x ∂ν t) ≤ 8 * F t := by
      let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
        (hDtime ht).1 (hDtime ht).2 le_rfl X.data.basepoint
      have hft : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (f t) :=
        hf.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
          (fun x => ⟨ht, mem_univ x⟩)
      have hA : Continuous (fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)) := by
        simpa only [metricRicci_apply] using
          (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
      have hH := (normSq_hessTensorAt_contMDiff (g t) hft).continuous
      have hQ : Continuous (q t) := (normGradSqFun_contMDiff (g t) hft).continuous
      have hfc : Continuous (f t) := hft.continuous
      have he : Continuous (e t) := continuousOn_univ.mp (hec.uncurry_left t ht)
      have hEt : Continuous (Edens t) := by dsimp only [Edens]; fun_prop
      have hiE := hEt.integrable_of_hasCompactSupport (μ := ν t)
        (HasCompactSupport.of_compactSpace _)
      have hiL := (continuousOn_univ.mp (hLc.uncurry_left t ht)).integrable_of_hasCompactSupport
        (μ := ν t) (HasCompactSupport.of_compactSpace _)
      change (∫ x, L t x ∂ν t) ≤ 8 * ∫ x, Edens t x ∂ν t
      rw [← integral_const_mul]
      exact integral_mono hiL (hiE.const_mul 8) (hpoint t ht)
    have hh := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ -1 / 2)
      (hmean.intervalIntegrable_of_Icc (by norm_num)) (hFsmall.const_mul 8) hspace
    rw [intervalIntegral.integral_const_mul] at hh
    refine ⟨hmean.intervalIntegrable_of_Icc (by norm_num), hh.trans ?_⟩
    have hmax0 := le_max_left (0 : ℝ) C1
    have hmax1 := le_max_right (0 : ℝ) C1
    simp only [macroAdjointL2Constant, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    change 8 * (∫ t in (-4 : ℝ)..(-1 / 2), F t) ≤ 64 * (max 0 C1 + 1)
    linarith only [hFbound, hmax0, hmax1]
  have hbase (t : ℝ) (ht : t ∈ D) (x : X.data.M) :
      (-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) + 1 / (-t) ≤
        (-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
          (-t) * normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x) + q t x +
          (-t) * q t x ^ 2 + (1 / (-t)) * Real.exp (α * f t x) + 1 / (-t) := by
    have hτ : 0 ≤ -t := by linarith only [ht.2]
    have hH := mul_nonneg hτ (normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (f t) x))
    have hQ := normGradSqFun_nonneg (g t) (f t) x
    have hQ2 := mul_nonneg hτ (sq_nonneg (q t x))
    have hExp := mul_nonneg (div_nonneg zero_le_one hτ) (Real.exp_nonneg (α * f t x))
    linarith only [hH, hQ, hQ2, hExp]
  constructor
  · apply hcomponent (fun t x => (metricScalarAt (g t) x) ^ 2 * e t x)
      (((hRc.pow 2).mul hec).congr (fun _ _ => rfl))
    intro t ht x
    have hτ : (1 / 2 : ℝ) ≤ -t := by linarith only [ht.2]
    have hA := normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x)
    have hInv := div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (hτ.trans' (by norm_num))
    have hSc := scalar_sq_le_dim_mul_normSq_ricci (g t) x
    rw [hdim] at hSc
    norm_num only [Nat.cast_ofNat] at hSc
    have hh := hbase t ht x
    have hsmall : (metricScalarAt (g t) x) ^ 2 ≤ 8 *
        ((-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) + 1 / (-t)) := by
      nlinarith only [hSc, mul_nonneg (sub_nonneg.mpr hτ) hA, hInv]
    exact (mul_le_mul_of_nonneg_right (hsmall.trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))) (Real.exp_nonneg _)).trans_eq (by
        dsimp only [Edens, e]; ring)
  · apply hcomponent e hec
    intro t ht x
    have hτ0 : 0 < -t := by linarith only [ht.2]
    have hτ4 : -t ≤ 4 := by linarith only [ht.1]
    have hInv : (1 / 4 : ℝ) ≤ 1 / (-t) :=
      (one_div_le_one_div_of_le hτ0 hτ4)
    have hA := mul_nonneg hτ0.le (normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x))
    have hh := hbase t ht x
    have hsmall : 1 ≤ 8 *
        ((-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) + 1 / (-t)) := by
      linarith only [hInv, hA]
    have hfinal := mul_le_mul_of_nonneg_right (hsmall.trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))) (Real.exp_nonneg (2 * α * f t x))
    simpa only [one_mul, Edens, e, mul_assoc] using hfinal
end RicciFlow.Bamler.Structure
