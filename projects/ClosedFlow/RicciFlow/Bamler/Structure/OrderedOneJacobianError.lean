/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.OneJacobianHeat
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoJacobianRegularity

/-! # The first actual differential length error from strong splitting -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Bamler.Structure
section ActualCoordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The positive regularization has the same derived error bound in the
original finite model. No coordinate-model or PDE transport is required. -/
theorem IsStrongSplittingMap.integral_regularized_gradient_length_error_sq_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t β : ℝ} {p : M} {y : Fin 2 → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) (hsmall : δ ≤ ε ^ 2 / 32)
    (hr : 0 < r) (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hβ : 0 ≤ β) :
    (∫ x, (regularizedGradientLength S.base.metric (y 0) β t x - 1) ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
        18 * Real.sqrt (9 * δ / ε) * (3 : ℝ) ^ ε⁻¹ + 2 * β ^ 2 := by
  have hε1 : ε < 1 := by linarith only [hε.2]
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε1.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε1
  have hsub := Icc_subset_Icc
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)
  have htδ : t ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := hsub ht
  have hord := splitting_time_order (T := T) hδ hδ1 hr
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let U := regularizedGradientLength S.base.metric (y 0) 0 t
  let V := regularizedGradientLength S.base.metric (y 0) β t
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (ha.trans htδ.1) (htδ.2.trans hord.2.le) hTb p
  have htime : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ Icc a b :=
    fun u hu => ⟨ha.trans hu.1, (hu.2.trans hord.2.le).trans hTb⟩
  have hg0 : LocallySmoothOn S.base.metric (Icc a b) := hg
  have hUj := regularizedGradientLength_continuousOn S.base.metric (y 0)
    (hg0.mono htime) (hy.smooth 0) 0
  have hVj := regularizedGradientLength_continuousOn S.base.metric (y 0)
    (hg0.mono htime) (hy.smooth 0) β
  have hUc : Continuous U := continuousOn_univ.mp (hUj.uncurry_left t htδ)
  have hVc : Continuous V := continuousOn_univ.mp (hVj.uncurry_left t htδ)
  have hiU : Integrable (fun x => (U x - 1) ^ 2) ν :=
    ((hUc.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace _)
  have hiV : Integrable (fun x => (V x - 1) ^ 2) ν :=
    ((hVc.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace _)
  have hdiff (x : M) : V x - U x ∈ Icc (0 : ℝ) β :=
    regularizedGradientLength_sub_unregularized_mem_Icc S.base.metric (y 0) hβ t x
  have hpoint (x : M) : (V x - 1) ^ 2 ≤ 2 * (U x - 1) ^ 2 + 2 * β ^ 2 := by
    have hd2 := (sq_le_sq₀ (hdiff x).1 hβ).mpr (hdiff x).2
    nlinarith only [hd2, sq_nonneg ((U x - 1) - (V x - U x))]
  have hiC : Integrable (fun _ : M => 2 * β ^ 2) ν := integrable_const _
  have hh := integral_mono hiV ((hiU.const_mul 2).add hiC) hpoint
  change (∫ x, (V x - 1) ^ 2 ∂ν) ≤
    ∫ x, 2 * (U x - 1) ^ 2 + 2 * β ^ 2 ∂ν at hh
  rw [integral_add (hiU.const_mul 2) hiC, integral_const_mul] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  let q := fun x => normGradSqFun (S.base.metric t) (y 0 t) x
  have hqj := contMDiffOn_gradient_energy_of_joint_metric_within_normed
    S.base.metric (hg0.mono htime).contMDiffOn (hy.smooth 0)
  have hqjc : ContinuousOn (Function.uncurry
      (fun v x => normGradSqFun (S.base.metric v) (y 0 v) x))
      (Icc (splittingStart T δ r) (splittingEnd T δ r) ×ˢ univ) := hqj.continuousOn
  have hqc : Continuous q := continuousOn_univ.mp (hqjc.uncurry_left t htδ)
  have hiq : Integrable (fun x => |q x - 1|) ν :=
    (hqc.sub continuous_const).abs.integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace _)
  have hroot (x : M) : (U x - 1) ^ 2 ≤ |q x - 1| := by
    have hq0 : 0 ≤ q x := normGradSqFun_nonneg _ _ _
    have hsq := Real.sq_sqrt hq0
    have hs0 := Real.sqrt_nonneg (q x)
    change (Real.sqrt (q x + 0 ^ 2) - 1) ^ 2 ≤ |q x - 1|
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
    by_cases hq1 : 1 ≤ q x
    · have hs1 : 1 ≤ Real.sqrt (q x) := Real.one_le_sqrt.mpr hq1
      rw [abs_of_nonneg (sub_nonneg.mpr hq1)]
      nlinarith only [hsq, hs1]
    · have hq1' : q x ≤ 1 := (lt_of_not_ge hq1).le
      have hs1 : Real.sqrt (q x) ≤ 1 := Real.sqrt_le_one.mpr hq1'
      have hp := mul_nonneg hs0 (sub_nonneg.mpr hs1)
      rw [abs_of_nonpos (sub_nonpos.mpr hq1')]
      nlinarith only [hsq, hp]
  have hmono := integral_mono hiU hiq hroot
  have hgram := hy.gram_rpow_integral_le_on_epsilon_band hS hK hg ha hTb
    hflow hcarrier hδ ⟨hε.1, hε1⟩ hsmall hr ht
    (show (1 : ℝ) ∈ Icc (1 : ℝ) ε⁻¹ from
      ⟨le_rfl, (one_le_inv₀ hε.1).mpr hε1.le⟩) 0 0
  have hqbound : (∫ x, |q x - 1| ∂ν) ≤
      Real.sqrt (9 * δ / ε) * (3 : ℝ) ^ ε⁻¹ := by
    change (∫ x, |(S.base.metric t).inner x
      (gradientFun (S.base.metric t) (y 0 t) x)
      (gradientFun (S.base.metric t) (y 0 t) x) - 1|
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ _
    simpa only [ite_true, Real.rpow_one] using hgram
  have hbase := hmono.trans hqbound
  change (∫ x, (V x - 1) ^ 2 ∂ν) ≤ _
  have hE : 0 ≤ Real.sqrt (9 * δ / ε) * (3 : ℝ) ^ ε⁻¹ := by positivity
  linarith only [hh, hbase, hE]
end ActualCoordinates
end RicciFlow.Bamler.Structure
