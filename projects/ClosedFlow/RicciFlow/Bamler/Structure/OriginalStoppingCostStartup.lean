/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalRetainedKernelDomination
import RicciFlow.Bamler.Structure.OriginalSlicingChargeMeasure
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCost

/-! # Uniform original-row startup cost from the actual common mass budget

At every fixed positive lower radius, actual retained-pole domination
integrates the SAME Qbeta against the original weighted macro measure.
The quantitative original charge budget and beta tending to zero produce
the unregularized stopping bound. No local cost/mass estimate is a premise.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- On every fixed upper-radius range, original unit splitting/staticity,
entropy and the potential cutoff give one uniform raw stopping-cost bound,
vanishing with the ORIGINAL error. No L2 bound on the charge is assumed. -/
theorem ClosedUnitRicciSource.original_stopping_cost_le_common_mass_bound
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {σ rmin r : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (hrmin : 0 < rmin) (hrange : r ∈ Icc rmin (1 / 10 : ℝ))
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    (y : Fin 2 → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4)) :
    twoCoordinateStoppingCost X.data.S.base.metric X.kernel y t q (t - r ^ 2) (t - σ * r ^ 2) ≤
      retainedKernelComparisonConstant A F (1 / 30720) (σ * rmin ^ 2) *
        originalSlicingChargeMassBound A δ 0 := by
  let g := X.data.S.base.metric
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let D := Icc (-4 : ℝ) (-1 / 2)
  let s0 := t - r ^ 2
  let d0 := t - σ * r ^ 2
  let α : ℝ := 1 / 30720
  let gap := σ * rmin ^ 2
  let C := retainedKernelComparisonConstant A F α gap
  let ν0 := fun v => conjugateKernelMeasure g K 0 p v
  let νq := fun v => conjugateKernelMeasure g K t q v
  let cost := twoCoordinateStoppingCost g K y t q s0 d0
  have hr : 0 < r := hrmin.trans_le hrange.1
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hrmax2 : r ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
    (sq_le_sq₀ hr.le (by norm_num)).2 hrange.2
  have hrmin2 : rmin ^ 2 ≤ r ^ 2 := (sq_le_sq₀ hrmin.le hr.le).2 hrange.1
  have hgap : 0 < gap := mul_pos hσ.1 (sq_pos_of_pos hrmin)
  have hα : α ∈ Ioo (0 : ℝ) 1 := by norm_num [α]
  have hC : 0 < C := retainedKernelComparisonConstant_pos _ _ _ _
  have hsd : s0 < d0 := by
    have hh := mul_lt_mul_of_pos_right hσ.2 hr2
    dsimp only [s0, d0]
    simp only [one_mul] at hh
    exact sub_lt_sub_left hh t
  have hdt : d0 < t := sub_lt_self t (mul_pos hσ.1 hr2)
  have hs3 : -3 ≤ s0 := by dsimp only [s0]; nlinarith only [ht.1, hrmax2]
  have hd1 : d0 ≤ -1 := by
    have hh := mul_nonneg hσ.1.le (sq_nonneg r)
    dsimp only [d0]
    linarith only [ht.2, hh]
  have hwin3 (v : ℝ) (hv : v ∈ Icc s0 d0) : v ∈ Icc (-3 : ℝ) (-1) :=
    ⟨hs3.trans hv.1, hv.2.trans hd1⟩
  have hwin : Icc s0 d0 ⊆ D := by
    intro v hv
    have hh := hwin3 v hv
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [g, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 8 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha8 : a ≤ -8 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    change a ≤ _ at hh
    linarith only [hh, hinv]
  have hDtime : D ⊆ Icc a 0 := fun v hv =>
    ⟨by linarith only [ha8, hv.1], by linarith only [hv.2]⟩
  have hDsplit : D ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hv.1, hv.2, hinv, hδ.2]
  have hys (i : Fin 2) := (hy.smooth i).mono (prod_mono hDsplit Subset.rfl)
  have hJD := hDtime.trans hJ'
  have has : a ≤ s0 := by linarith only [ha8, hs3]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hwindowTime : Icc s0 d0 ⊆ Icc a t := Icc_subset_Icc has hdt.le
  have haT : a < t := has.trans_lt (hsd.trans hdt)
  have holdgap (v : ℝ) (hv : v ∈ Icc s0 d0) : t - v ∈ Icc gap (1 / 10 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hrmin2 hσ.1.le
    dsimp only [s0, d0, gap] at hv ⊢
    constructor <;> nlinarith only [hv.1, hv.2, hrmax2, hm]
  have happrox (β : ℝ) (hβ : 0 < β) :
      cost ≤ C * originalSlicingChargeMassBound A δ β + 2 * β := by
    let Q := twoCoordinateSlicingCharge g y β
    let W := fun v => ∫ x, macroJacobianTimeCutoff v * Q v x *
      Real.exp (α * kernelPotential g K v 0 p x) ∂ν0 v
    let G := fun v => ∫ x, Q v x ∂νq v
    have hbound := X.original_slicing_charge_integrable_and_le (α := α) hdim A htime hδ ha hJ hN
      hstatic y hy (by norm_num [α]) hβ
    have hQc := X.data.isSolution.twoCoordinateSlicingCharge_continuousOn y hJD hys hβ
    have hGc : ContinuousOn G (Icc s0 d0) :=
      hK.continuousOn_conjugate_moving_integral hg haT ht0 q hwindowTime Q
        (hQc.mono (prod_mono hwin Subset.rfl))
    have hWiOn := hbound.2.1
    change IntegrableOn W D at hWiOn
    have hWi : IntervalIntegrable W volume (-4) (-1 / 2) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr hWiOn
    have hWsmall : IntervalIntegrable W volume s0 d0 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hsd.le).mpr (hWiOn.mono_set hwin)
    have hpoint (v : ℝ) (hv : v ∈ Icc s0 d0) : G v ≤ C * W v := by
      have hvD := hwin hv
      have hv0 : v < 0 := (hv.2.trans_lt hdt).trans_le ht0
      have hav : a ≤ v := has.trans hv.1
      let : IsProbabilityMeasure (ν0 v) := hK.isProbabilityMeasure_conjugate hav hv0.le le_rfl p
      let : IsFiniteMeasureOnCompacts (ν0 v) := inferInstance
      let w := fun x => Real.exp (α * kernelPotential g K v 0 p x)
      have hf := (kernelPotential_contMDiff hK hav hv0 le_rfl p).continuous
      have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
      have hw0 (x : X.data.M) : 0 ≤ w x := Real.exp_nonneg _
      have hQv : Continuous (Q v) := continuousOn_univ.mp (hQc.uncurry_left v hvD)
      have hiw : Integrable (Q v) ((ν0 v).withDensity (fun x => ENNReal.ofReal (w x))) := by
        apply (integrable_withDensity_iff hw.measurable.ennreal_ofReal (by simp)).mpr
        have hi : Integrable (fun x => Q v x * w x) (ν0 v) :=
          (hQv.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simpa only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul, mul_comm] using hi
      have hdom := X.conjugate_measure_le_weighted_macro_at_retained_pole hdim A F
        hα hgap htime hδ ha hJ hN hstatic ht (holdgap v hv) q hq
      have hm := integral_mono_measure hdom
        (Filter.Eventually.of_forall (fun x => hbound.1 v hvD x))
        (hiw.smul_measure ENNReal.ofReal_ne_top)
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC.le, smul_eq_mul,
        integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal (by simp)] at hm
      simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul] at hm
      have heq : (∫ x, w x * Q v x ∂ν0 v) = ∫ x, Q v x * w x ∂ν0 v := by
        apply integral_congr_ae
        filter_upwards with x
        exact mul_comm _ _
      rw [heq] at hm
      change G v ≤ C * ∫ x, macroJacobianTimeCutoff v * Q v x * w x ∂ν0 v
      simp only [macroJacobianTimeCutoff_eq_one (hwin3 v hv), one_mul]
      exact hm
    have hW0 : 0 ≤ᵐ[volume.restrict (Ioc (-4 : ℝ) (-1 / 2))] W := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact integral_nonneg (fun x => mul_nonneg
        (mul_nonneg (macroJacobianTimeCutoff_mem_Icc v).1
          (hbound.1 v ⟨hv.1.le, hv.2⟩ x)) (Real.exp_nonneg _))
    have hsmallW := intervalIntegral.integral_mono_interval
      (show (-4 : ℝ) ≤ s0 by linarith only [hs3]) hsd.le
      (show d0 ≤ (-1 / 2 : ℝ) by linarith only [hd1]) hW0 hWi
    have hmass := hbound.2.2
    change (∫ v in (-4 : ℝ)..(-1 / 2), W v) ≤ originalSlicingChargeMassBound A δ β at hmass
    have hgint := intervalIntegral.integral_mono_on hsd.le
      (hGc.intervalIntegrable_of_Icc (μ := volume) hsd.le) (hWsmall.const_mul C) hpoint
    rw [intervalIntegral.integral_const_mul] at hgint
    have hown := hgint.trans
      (mul_le_mul_of_nonneg_left (hsmallW.trans hmass) hC.le)
    have hlo := X.data.isSolution.stopping_cost_le_slicing_charge_add_two_mul y hJD hys
      hK hg has hsd hdt ht0 hDtime hwin hβ q
    change cost ≤ (∫ v in s0..d0, G v) + 2 * β at hlo
    linarith only [hlo, hown]
  have hc : Continuous (fun β : ℝ => C * originalSlicingChargeMassBound A δ β + 2 * β) := by
    unfold originalSlicingChargeMassBound
    fun_prop
  have hl := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hh := ge_of_tendsto hl (Filter.mem_of_superset self_mem_nhdsWithin
    (fun β hβ => happrox β hβ))
  simpa only [mul_zero, add_zero] using hh
end RicciFlow.Bamler.Structure
