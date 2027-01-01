/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenJoint
import RicciFlow.Bamler.Structure.ImprovedL2

/-! # The weighted energy integral of the joint route

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_int_nabf_4_bound` (line 6941) from
`Prop_improved_L2` (line 2176). We prove `SplitFiberWeightedEnergyIntegralStatementGen`.

The improved estimate is used at the pole `(basepoint, 0)` with `r = 7/5`, `θ = 1/2`,
`α = 0`. Its time band `[-(11/10) r², -θ r²] = [-2.156, -0.98]` contains `(-2,-1)`, and it
needs the kernel slab to start by `-2 r² = -3.92 ≥ -4`. On `(-2,-1)` the backward time
`τ = -t` is at least `1` and the weight `min(|ω_k|², 1)` lies in `[0,1]`, so the weighted
integrand is at most `τ |∇f|⁴`, a term of the improved integrand. The entropy floor
`N(98/25) ≥ -(A + 13 n)` comes from the two-scale Nash comparison with the static scalar floor
`R ≥ -1` at time `-98/25` (as `pole_entropy_floor_gen` in `Prop173FloorSelectionGenOsc`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The arithmetic of the two-scale comparison at age `98/25`. -/
theorem entropy_floor_arith_joint {N1 N2 m lq A : ℝ} (h2 : N1 - m / 2 * lq ≤ N2)
    (hl : lq ≤ 26) (hm : 1 ≤ m) (hN : -A ≤ N1) : -(A + 13 * m) ≤ N2 := by
  have hmul : m / 2 * lq ≤ m / 2 * 26 := mul_le_mul_of_nonneg_left hl (by linarith only [hm])
  linarith only [h2, hmul, hN, hm]

/-- The pole entropy floor at age `98/25 = 2 (7/5)²` of a normalized source, from the
two-scale Nash comparison with the static scalar floor `R ≥ -1`. -/
theorem ClosedUnitRicciSource.pole_entropy_floor_joint
    (hn0 : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hst : X.almostStatic δ) :
    -(A + 13 * (Module.finrank ℝ E : ℝ)) ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (0 - 98 / 25) 0 X.data.basepoint := by
  let S := X.data.S
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hK : IsEvolvingHeatKernel S.base.metric X.kernelStart 0 X.kernel := by
    have hh := X.isKernel
    rwa [htime] at hh
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hR (x : X.data.M) : (-1 : ℝ) ≤ S.scalar (0 - 98 / 25) x := by
    have hband : (0 - 98 / 25 : ℝ) ∈ Icc (splittingStart X.time δ 1)
        (splittingEnd X.time δ 1) := by
      simp only [splittingStart, splittingEnd, htime, one_pow, mul_one, zero_sub]
      constructor <;> linarith only [hinv, hδ.2]
    have hh := hst.scalar_lower (0 - 98 / 25) hband x
    simp only [inv_one, one_pow, mul_one] at hh
    exact (by linarith only [hδ.2] : (-1 : ℝ) ≤ -δ).trans hh
  have hh := pointedNashEntropy_two_scale S X.data.isSolution hK hg le_rfl hflow hcarrier
    hn0 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 98 / 25)
    (by linarith only [ha4] : (98 / 25 : ℝ) ≤ 0 - X.kernelStart) X.data.basepoint hR
  have hnR : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn0
  set q : ℝ := 98 / 25 / 1 * (1 - 2 * (-1) / (Module.finrank ℝ E : ℝ) * (98 / 25 - 1))
    with hqdef
  have hc : 2 * (-1 : ℝ) / (Module.finrank ℝ E : ℝ) ≥ -2 := by
    rw [ge_iff_le, le_div_iff₀ (by linarith only [hnR])]
    linarith only [hnR]
  have hq : q ≤ 27 := by
    rw [hqdef]
    nlinarith only [hc]
  have hlog : Real.log q ≤ 26 :=
    (Real.log_le_sub_one_of_pos hh.1).trans (by linarith only [hq])
  have hN' : -A ≤ pointedNashEntropy S.base.metric X.kernel (0 - 1) 0 X.data.basepoint := by
    simpa only [ClosedUnitRicciSource.entropy, htime] using hN
  have h2 := hh.2.1
  simp only [SolutionOn.family] at h2
  exact entropy_floor_arith_joint h2 hlog hnR hN'

/-- The constant of the weighted energy integral: dimension and entropy budget only. -/
def splitWeightedEnergyConstantGen (n : ℕ) (A : ℝ) : ℝ :=
  max 0 (improvedL2TimeConstant n (A + 13 * (n : ℝ)) * |Real.log (1 / 2)|)

/-- **The weighted energy integral on one normalized row.** -/
theorem ClosedUnitRicciSource.splitWeightedEnergyTimeIntegral_le {k : ℕ}
    (hn0 : 0 < Module.finrank ℝ E) (A : ℝ) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 4))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hst : X.almostStatic δ) (y : Fin k → ℝ → X.data.M → ℝ) :
    splitWeightedEnergyTimeIntegralGen X y ≤
      ENNReal.ofReal (splitWeightedEnergyConstantGen (Module.finrank ℝ E) A) := by
  have : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn0⟩
  have hinv : 4 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have ha4 : X.kernelStart ≤ -4 := by
    have hh := ha
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hh
    linarith only [hh, hinv]
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    have hh := X.isKernel
    rwa [htime] at hh
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo X.kernelStart 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hP0 := X.pole_entropy_floor_joint hn0 A htime hδ ha hJ hN hst
  have hP : -(A + 13 * (Module.finrank ℝ E : ℝ)) ≤
      pointedNashEntropy X.data.S.base.metric X.kernel (0 - 2 * (7 / 5) ^ 2) 0
        X.data.basepoint := by
    have he : (0 : ℝ) - 2 * (7 / 5) ^ 2 = 0 - 98 / 25 := by norm_num
    rw [he]
    exact hP0
  obtain ⟨hi, hb⟩ := improved_weighted_energy_integrable_and_le_log X.data.S X.data.isSolution
    hflow hcarrier hg hK (r := 7 / 5) (θ := 1 / 2) (α := 0)
    (by norm_num; linarith only [ha4]) (by norm_num) le_rfl ⟨by norm_num, by norm_num⟩
    X.data.basepoint ⟨le_rfl, by positivity⟩ hP
  let F : ℝ → ℝ := fun t =>
    let f := kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint
    let q := normGradSqFun (X.data.S.base.metric t) f
    ∫ x, ((0 - t) * normSq0S (X.data.S.base.metric t) x 2
        (metricRicciAt (X.data.S.base.metric t) x) +
      (0 - t) * normSq0S (X.data.S.base.metric t) x 2
        (hessTensorAt (X.data.S.base.metric t) f x) +
      q x + (0 - t) * (q x) ^ 2 + (1 / (0 - t)) * Real.exp (0 * f x) + 1 / (0 - t)) *
      Real.exp (2 * 0 * f x)
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t
  have hsd : (0 : ℝ) - 11 / 10 * (7 / 5) ^ 2 ≤ 0 - 1 / 2 * (7 / 5) ^ 2 := by norm_num
  change IntervalIntegrable F volume _ _ at hi
  change (∫ t in (0 - 11 / 10 * (7 / 5) ^ 2)..(0 - 1 / 2 * (7 / 5) ^ 2), F t) ≤ _ at hb
  have hFi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hsd).mp hi
  rw [intervalIntegral.integral_of_le hsd] at hb
  -- Everything at one regular time of the slab.
  have hslab (t : ℝ) (ht : t ∈ Ioc ((0 : ℝ) - 11 / 10 * (7 / 5) ^ 2) (0 - 1 / 2 * (7 / 5) ^ 2)) :
      0 < 0 - t ∧ (∀ x, 0 ≤ normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x) ∧
      (∀ x, (0 - t) * normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2 ≤
        (let f := kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint
        let q := normGradSqFun (X.data.S.base.metric t) f
        ((0 - t) * normSq0S (X.data.S.base.metric t) x 2
            (metricRicciAt (X.data.S.base.metric t) x) +
          (0 - t) * normSq0S (X.data.S.base.metric t) x 2
            (hessTensorAt (X.data.S.base.metric t) f x) +
          q x + (0 - t) * (q x) ^ 2 + (1 / (0 - t)) * Real.exp (0 * f x) + 1 / (0 - t)) *
          Real.exp (2 * 0 * f x))) ∧
      Integrable (fun x => (0 - t) * normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2)
        (conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ∧
      (ENNReal.ofReal (∫ x, (0 - t) * normGradSqFun (X.data.S.base.metric t)
        (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
        ENNReal.ofReal (F t)) := by
    have hst : X.kernelStart ≤ t := by
      have h1 := ht.1
      norm_num at h1
      linarith only [h1, ha4]
    have htT : t < 0 := by
      have h2 := ht.2
      norm_num at h2
      linarith only [h2]
    have hτ : 0 < 0 - t := by linarith only [htT]
    let g := X.data.S.base.metric
    let f := kernelPotential g X.kernel t 0 X.data.basepoint
    have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f :=
      kernelPotential_contMDiff hK hst htT le_rfl X.data.basepoint
    have hq : Continuous (normGradSqFun (g t) f) :=
      (normGradSqFun_contMDiff (g t) hf).continuous
    have hH : Continuous (fun x => normSq0S (g t) x 2 (hessTensorAt (g t) f x)) :=
      (normSq_hessTensorAt_contMDiff (g t) hf).continuous
    have hA : Continuous (fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
    have : IsProbabilityMeasure
        (conjugateKernelMeasure g X.kernel 0 X.data.basepoint t) :=
      hK.isProbabilityMeasure_conjugate hst htT.le le_rfl X.data.basepoint
    have hq0 (x : X.data.M) : 0 ≤ normGradSqFun (g t) f x :=
      metric_inner_self_nonneg (g t) x _
    have hbig : Continuous (fun x =>
        ((0 - t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
          (0 - t) * normSq0S (g t) x 2 (hessTensorAt (g t) f x) +
          normGradSqFun (g t) f x + (0 - t) * (normGradSqFun (g t) f x) ^ 2 +
          (1 / (0 - t)) * Real.exp (0 * f x) + 1 / (0 - t)) * Real.exp (2 * 0 * f x)) := by
      have hex : Continuous (fun x => Real.exp (0 * f x)) :=
        Real.continuous_exp.comp (continuous_const.mul hf.continuous)
      have hex2 : Continuous (fun x => Real.exp (2 * 0 * f x)) :=
        Real.continuous_exp.comp (continuous_const.mul hf.continuous)
      exact (((((continuous_const.mul hA).add (continuous_const.mul hH)).add hq).add
        (continuous_const.mul (hq.pow 2))).add (continuous_const.mul hex) |>.add
        continuous_const).mul hex2
    have hsmall : Continuous (fun x => (0 - t) * normGradSqFun (g t) f x ^ 2) :=
      continuous_const.mul (hq.pow 2)
    have hint (φ : X.data.M → ℝ) (hφ : Continuous φ) :
        Integrable φ (conjugateKernelMeasure g X.kernel 0 X.data.basepoint t) :=
      hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle (x : X.data.M) : (0 - t) * normGradSqFun (g t) f x ^ 2 ≤
        ((0 - t) * normSq0S (g t) x 2 (metricRicciAt (g t) x) +
          (0 - t) * normSq0S (g t) x 2 (hessTensorAt (g t) f x) +
          normGradSqFun (g t) f x + (0 - t) * (normGradSqFun (g t) f x) ^ 2 +
          (1 / (0 - t)) * Real.exp (0 * f x) + 1 / (0 - t)) * Real.exp (2 * 0 * f x) := by
      have h1 := mul_nonneg hτ.le (normSq0S_nonneg (g t) x 2 (metricRicciAt (g t) x))
      have h2 := mul_nonneg hτ.le (normSq0S_nonneg (g t) x 2 (hessTensorAt (g t) f x))
      have h3 : 0 ≤ 1 / (0 - t) := (one_div_pos.mpr hτ).le
      have h4 := hq0 x
      simp only [zero_mul, mul_zero, Real.exp_zero, mul_one]
      linarith only [h1, h2, h3, h4]
    refine ⟨hτ, hq0, hle, hint _ hsmall, ENNReal.ofReal_le_ofReal ?_⟩
    exact integral_mono (hint _ hsmall) (hint _ hbig) hle
  -- The weighted integrand at times of `(-2,-1)`.
  have hrow (t : ℝ) (ht : t ∈ Ioo (-2 : ℝ) (-1)) :
      (∫⁻ x, ENNReal.ofReal (splitWeightedGradientIntegrandGen X y t x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
        ENNReal.ofReal (F t) := by
    have ht' : t ∈ Ioc ((0 : ℝ) - 11 / 10 * (7 / 5) ^ 2) (0 - 1 / 2 * (7 / 5) ^ 2) := by
      constructor <;> norm_num <;> linarith only [ht.1, ht.2]
    obtain ⟨hτ, -, -, hint, hF⟩ := hslab t ht'
    refine le_trans ?_ hF
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x => mul_nonneg hτ.le (sq_nonneg _))]
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    have hw0 : 0 ≤ splitFiberWeightGen X y t x := le_min (sq_nonneg _) zero_le_one
    have hw1 : splitFiberWeightGen X y t x ≤ 1 := min_le_right _ _
    have hτ1 : 1 ≤ 0 - t := by linarith only [ht.2]
    have hs := sq_nonneg (normGradSqFun (X.data.S.base.metric t)
      (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x)
    unfold splitWeightedGradientIntegrandGen
    calc _ ≤ normGradSqFun (X.data.S.base.metric t)
          (kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint) x ^ 2 :=
          mul_le_of_le_one_right hs hw1
      _ ≤ _ := le_mul_of_one_le_left hs hτ1
  have hFnn : 0 ≤ᵐ[volume.restrict
      (Ioc ((0 : ℝ) - 11 / 10 * (7 / 5) ^ 2) (0 - 1 / 2 * (7 / 5) ^ 2))] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨hτ, -, hle, -, -⟩ := hslab t ht
    exact integral_nonneg fun x => (mul_nonneg hτ.le (sq_nonneg _)).trans (hle x)
  have hsub : Ioo (-2 : ℝ) (-1) ⊆
      Ioc ((0 : ℝ) - 11 / 10 * (7 / 5) ^ 2) (0 - 1 / 2 * (7 / 5) ^ 2) := by
    intro t ht
    constructor <;> norm_num <;> linarith only [ht.1, ht.2]
  calc splitWeightedEnergyTimeIntegralGen X y
      ≤ ∫⁻ t in Ioo (-2 : ℝ) (-1), ENNReal.ofReal (F t) :=
        setLIntegral_mono' measurableSet_Ioo hrow
    _ ≤ ∫⁻ t in Ioc ((0 : ℝ) - 11 / 10 * (7 / 5) ^ 2) (0 - 1 / 2 * (7 / 5) ^ 2),
        ENNReal.ofReal (F t) := lintegral_mono_set hsub
    _ = ENNReal.ofReal (∫ t in Ioc ((0 : ℝ) - 11 / 10 * (7 / 5) ^ 2)
        (0 - 1 / 2 * (7 / 5) ^ 2), F t) := (ofReal_integral_eq_lintegral_ofReal hFi hFnn).symm
    _ ≤ ENNReal.ofReal (splitWeightedEnergyConstantGen (Module.finrank ℝ E) A) :=
        ENNReal.ofReal_le_ofReal (hb.trans (le_max_right _ _))

/-- **`eq_int_nabf_4_bound` with the capped weight.** Bamler III, line 6941, from
`Prop_improved_L2` (line 2176). -/
theorem splitFiberWeightedEnergyIntegralGen (n : ℕ) :
    SplitFiberWeightedEnergyIntegralStatementGen.{u} E n := by
  intro hdim hn A
  have hn0 : 0 < Module.finrank ℝ E := by omega
  refine ⟨splitWeightedEnergyConstantGen (Module.finrank ℝ E) A, le_max_left _ _, ?_⟩
  intro X δ y hrows
  exact Filter.Eventually.of_forall fun i =>
    (X i).splitWeightedEnergyTimeIntegral_le hn0 A (hrows.time_eq i)
      ⟨hrows.tolerance_pos i, hrows.tolerance_le i⟩ (hrows.kernel_start i) (hrows.regular i)
      (hrows.entropy i) (hrows.static i) (y i)

end RicciFlow.Bamler.Structure
