/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ImprovedL2Integral
import RicciFlow.Bamler.Structure.UnitPotentialVolumeEnergy
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity

/-! # Slicing energy from literal static source data

The general improved L2 theorem supplies the fourth potential-gradient budget
without almost-selfsimilarity. Staticity admits age four and bounds its scalar
term; two-scale entropy controls that older entropy by the unit entropy.
The original supplied kernel and original source solution are used throughout.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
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

/-- Literal staticity and unit entropy give the age-four entropy needed by
the general improved L2 estimate. Almost-selfsimilarity is not required. -/
theorem ClosedUnitRicciSource.entropy_age_four_lower_of_static
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hst : X.almostStatic δ) :
    -(A + 20) ≤ pointedNashEntropy X.data.S.base.metric X.kernel (-4) 0 X.data.basepoint := by
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel :=
    htime ▸ X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := htime ▸ hJ
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hR : ∀ x : X.data.M, (-1 : ℝ) ≤ X.data.S.scalar (-4) x := by
    intro x
    have hband : (-4 : ℝ) ∈
        Icc (splittingStart X.time δ 1) (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hinv, hδ.2]
    have hh := hst.scalar_lower (-4) hband x
    simp only [inv_one, one_pow, mul_one] at hh
    change -1 ≤ metricScalarAt (X.data.S.base.metric (-4)) x
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hh := pointedNashEntropy_two_scale X.data.S X.data.isSolution hK
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ') le_rfl
    (Ioo_subset_Icc_self.trans hJ') (hJ'.trans X.domain.regular_subset)
    (by omega : 0 < Module.finrank ℝ E) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) ≤ 4) (by linarith only [ha4] : (4 : ℝ) ≤ 0 - X.kernelStart)
    X.data.basepoint (by simpa only [zero_sub] using hR)
  simp only [SolutionOn.family, hdim, Nat.cast_ofNat, div_one, zero_sub] at hh
  have hq : (4 : ℝ) * (1 - 2 * (-1) / 4 * (4 - 1)) ≤ 10 := by norm_num
  have hlog := (Real.log_le_log hh.1 hq).trans
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10))
  have hN1 : -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (-1) 0 X.data.basepoint := by
    simpa only [ClosedUnitRicciSource.entropy, htime, zero_sub] using hN
  norm_num only [show (4 : ℝ) / 2 = 2 by norm_num] at hh hlog
  linarith only [hh.2.1, hlog, hN1]

/-- The actual unweighted fourth potential-gradient moment on the slicing
band has a uniform entropy-dependent budget from staticity alone. -/
theorem ClosedUnitRicciSource.potential_fourth_slicing_integrable_and_le_of_static
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hst : X.almostStatic δ) :
    let G := fun t => ∫ x, normGradSqFun (X.data.S.base.metric t)
      (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t
    ContinuousOn G (Icc (-2 : ℝ) (-1)) ∧ IntegrableOn G (Icc (-2 : ℝ) (-1)) ∧
      (∫ t in (-2 : ℝ)..(-1), G t) ≤
        improvedL2TimeConstant 4 (A + 20) * |Real.log (1 / 2 : ℝ)| := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let g := X.data.S.base.metric
  let f := fun t => kernelPotential g X.kernel t 0 X.data.basepoint
  let q := fun t => normGradSqFun (g t) (f t)
  let ν := fun t => conjugateKernelMeasure g X.kernel 0 X.data.basepoint t
  let G := fun t => ∫ x, q t x ^ 2 ∂ν t
  let F := fun t => ∫ x, (-t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
    (-t) * normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x) + q t x +
    (-t) * q t x ^ 2 + 1 / (-t) + 1 / (-t) ∂ν t
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := htime ▸ X.isKernel
  have hJ' : Icc X.kernelStart 0 ⊆ X.domain.regular := htime ▸ hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, htime, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hN4 := X.entropy_age_four_lower_of_static hdim A htime hδ ha hJ hN hst
  have hfull := improved_weighted_energy_integrable_and_le_log X.data.S X.data.isSolution
    (Ioo_subset_Icc_self.trans hJ') (hJ'.trans X.domain.regular_subset) hg hK
    (a := X.kernelStart) (b := 0) (T := 0)
    (r := Real.sqrt 2) (θ := 1 / 2) (α := 0) (Y := A + 20)
    (by simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), zero_sub,
      show (2 : ℝ) * 2 = 4 by norm_num] using ha4)
    (Real.sqrt_pos.mpr (by norm_num)) le_rfl (by norm_num) X.data.basepoint
    (by
      constructor
      · norm_num
      · positivity)
    (by simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), zero_sub,
      show (2 : ℝ) * 2 = 4 by norm_num] using hN4)
  have hfull' : IntervalIntegrable F volume (-11 / 5) (-1) ∧
      (∫ t in (-11 / 5 : ℝ)..(-1), F t) ≤
        improvedL2TimeConstant 4 (A + 20) * |Real.log (1 / 2 : ℝ)| := by
    convert hfull using 1 <;>
      norm_num [F, f, q, ν, g, hdim, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hFi, hFb⟩ := hfull'
  have htimeband : Icc (-2 : ℝ) (-1) ⊆ Ico X.kernelStart 0 :=
    fun t ht => ⟨by linarith only [ha4, ht.1], by linarith only [ht.2]⟩
  have hm := hg.contMDiffOn.mono
    (prod_mono (fun t ht => ⟨(htimeband ht).1, (htimeband ht).2.le⟩) Subset.rfl)
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono htimeband Subset.rfl)
  have hqc := gradient_norm_sq_continuousOn_family g hm f hf
  have hGc : ContinuousOn G (Icc (-2 : ℝ) (-1)) :=
    hK.continuousOn_conjugate_moving_integral hg (by linarith only [ha4]) le_rfl
      X.data.basepoint (fun t ht => ⟨(htimeband ht).1, (htimeband ht).2.le⟩)
      (fun t x => q t x ^ 2) (hqc.pow 2)
  have hGi : IntervalIntegrable G volume (-2) (-1) :=
    hGc.intervalIntegrable_of_Icc (by norm_num)
  have hFnonneg (t : ℝ) (ht : t ∈ Icc (-11 / 5 : ℝ) (-1)) : 0 ≤ F t := by
    apply integral_nonneg
    intro x
    have hτ : 0 ≤ -t := by linarith only [ht.2]
    have hR := normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x)
    have hH := normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (f t) x)
    have hq := metric_inner_self_nonneg (g t) x (gradientFun (g t) (f t) x)
    change 0 ≤ q t x at hq
    positivity
  have hpoint (t : ℝ) (ht : t ∈ Icc (-2 : ℝ) (-1)) : G t ≤ F t := by
    let _ : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htimeband ht).1 (htimeband ht).2.le
        le_rfl X.data.basepoint
    have hfs := kernelPotential_contMDiff hK (htimeband ht).1 (htimeband ht).2
      le_rfl X.data.basepoint
    have hi {u : X.data.M → ℝ} (hc : Continuous u) : Integrable u (ν t) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hRcont : Continuous (fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
    have hHcont := (normSq_hessTensorAt_contMDiff (g t) hfs).continuous
    have hqcont := normGradSqFun_continuous (g t) hfs
    have hFc := (((((hRcont.const_mul (-t)).add (hHcont.const_mul (-t))).add
      hqcont).add ((hqcont.pow 2).const_mul (-t))).add_const (1 / (-t))).add_const
        (1 / (-t))
    apply integral_mono (hi (hqcont.pow 2)) (hi hFc)
    intro x
    change q t x ^ 2 ≤ -t * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
      -t * normSq0S (g t) x 2 (hessTensorAt (g t) (f t) x) + q t x +
      -t * q t x ^ 2 + 1 / (-t) + 1 / (-t)
    have hτ : 1 ≤ -t := by linarith only [ht.2]
    have hR := normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x)
    have hH := normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) (f t) x)
    have hq := metric_inner_self_nonneg (g t) x (gradientFun (g t) (f t) x)
    change 0 ≤ q t x at hq
    have hinv : 0 ≤ 1 / (-t) := by positivity
    nlinarith [sq_nonneg (q t x), mul_nonneg (le_trans zero_le_one hτ) hR,
      mul_nonneg (le_trans zero_le_one hτ) hH,
      mul_nonneg (sub_nonneg.mpr hτ) (sq_nonneg (q t x))]
  have hFsmall : IntervalIntegrable F volume (-2) (-1) :=
    hFi.mono_set (by
      rw [uIcc_of_le (by norm_num : (-2 : ℝ) ≤ -1),
        uIcc_of_le (by norm_num : (-11 / 5 : ℝ) ≤ -1)]
      exact Icc_subset_Icc (by norm_num) le_rfl)
  refine ⟨hGc, (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hGi, ?_⟩
  calc
    _ ≤ ∫ t in (-2 : ℝ)..(-1), F t :=
      intervalIntegral.integral_mono_on (by norm_num) hGi hFsmall hpoint
    _ ≤ ∫ t in (-11 / 5 : ℝ)..(-1), F t :=
      intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hFnonneg t ⟨ht.1.le, ht.2⟩) hFi
    _ ≤ _ := hFb

end RicciFlow.Bamler.Structure
