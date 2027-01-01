/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.TwoScalarJacobianError
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoJacobianRegularity

/-! # Original-model ordered Jacobian error from actual strong splitting -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.Operator RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff Matrix ENNReal
namespace RicciFlow.Bamler.Structure
section ActualCoordinates
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Strong splitting produces the actual spatial Jacobian squared-error
bound at EVERY time of the fixed closed target band. It is uniform in the
source, pole, radius and time; its right side tends to zero with δ. -/
theorem IsStrongSplittingMap.integral_ordered_two_jacobian_error_sq_le_on_epsilon_band
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r t : ℝ} {p : M} {y : Fin 2 → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo (splittingStart T δ r) T ⊆ J.regular)
    (hcarrier : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) (hsmall : δ ≤ ε ^ 2 / 32)
    (hr : 0 < r) (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    (∫ x, (regularizedOrderedTwoJacobian S.base.metric y 0 t x - 1) ^ 2
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤
        9 * Real.sqrt (9 * δ / ε) * (3 : ℝ) ^ ε⁻¹ := by
  have hε1 : ε < 1 := by linarith only [hε.2]
  have hεsq : ε ^ 2 ≤ ε := by
    nlinarith only [mul_nonneg hε.1.le (sub_nonneg.mpr hε1.le)]
  have hδε : δ ≤ ε := by linarith only [hsmall, hεsq, hε.1]
  have hδ1 : δ < 1 := hδε.trans_lt hε1
  have hsub : Icc (splittingStart T ε r) (splittingEnd T ε r) ⊆
      Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ hδ hδε) (sq_nonneg r)) T)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T)
  have htδ := hsub ht
  have hord := splitting_time_order (T := T) hδ hδ1 hr
  have htT := htδ.2.trans_lt hord.2
  let g := S.base.metric t
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let A := fun x => g.inner x (gradientFun g (y 0 t) x) (gradientFun g (y 0 t) x)
  let B := fun x => g.inner x (gradientFun g (y 0 t) x) (gradientFun g (y 1 t) x)
  let C := fun x => g.inner x (gradientFun g (y 1 t) x) (gradientFun g (y 1 t) x)
  let D := fun x => Real.sqrt (A x * C x - B x ^ 2)
  let E := Real.sqrt (9 * δ / ε) * (3 : ℝ) ^ ε⁻¹
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (ha.trans htδ.1) htT.le hTb p
  have hmetric := hg.contMDiffOn.mono (prod_mono
    (show Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ Icc a b from
      fun u hu => ⟨ha.trans hu.1, (hu.2.trans hord.2.le).trans hTb⟩) Subset.rfl)
  have hpair (i j : Fin 2) : Continuous (fun x => g.inner x
      (gradientFun g (y i t) x) (gradientFun g (y j t) x)) := by
    have hh := (gradient_pairing_contMDiffOn_family S.base.metric hmetric
      (y i) (y j) (hy.smooth i) (hy.smooth j)).continuousOn
    exact hh.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨htδ, mem_univ x⟩)
  have hA : Continuous A := hpair 0 0
  have hB : Continuous B := hpair 0 1
  have hC : Continuous C := hpair 1 1
  have hD : Continuous D := ((hA.mul hC).sub (hB.pow 2)).sqrt
  have hiA : Integrable (fun x => (A x - 1) ^ 2) ν :=
    ((hA.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
    (HasCompactSupport.of_compactSpace _)
  have hiB : Integrable (fun x => B x ^ 2) ν :=
    (hB.pow 2).integrable_of_hasCompactSupport (μ := ν)
    (HasCompactSupport.of_compactSpace _)
  have hiC : Integrable (fun x => (C x - 1) ^ 2) ν :=
    ((hC.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
    (HasCompactSupport.of_compactSpace _)
  have hiD : Integrable (fun x => (D x - 1) ^ 2) ν :=
    ((hD.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
    (HasCompactSupport.of_compactSpace _)
  have hm := integral_mono hiD (((hiA.add hiC).add hiB).const_mul 3)
    (fun x => sqrt_two_gradient_gram_error_sq_le g x
      (gradientFun g (y 0 t) x) (gradientFun g (y 1 t) x))
  have hsum : (∫ x, 3 * ((A x - 1) ^ 2 + (C x - 1) ^ 2 + B x ^ 2) ∂ν) =
      3 * ((∫ x, (A x - 1) ^ 2 ∂ν) + (∫ x, (C x - 1) ^ 2 ∂ν) +
        ∫ x, B x ^ 2 ∂ν) := by
    rw [integral_const_mul]
    have hAC := integral_add hiA hiC
    have hAll := integral_add (hiA.add hiC) hiB
    simp only [Pi.add_apply] at hAC hAll
    rw [hAC] at hAll
    exact congrArg (fun r : ℝ => 3 * r) hAll
  change (∫ x, (D x - 1) ^ 2 ∂ν) ≤
    ∫ x, 3 * ((A x - 1) ^ 2 + (C x - 1) ^ 2 + B x ^ 2) ∂ν at hm
  rw [hsum] at hm
  have hp : (2 : ℝ) ∈ Icc (1 : ℝ) ε⁻¹ := by
    refine ⟨by norm_num, ?_⟩
    rw [inv_eq_one_div, le_div_iff₀ hε.1]
    linarith only [hε.2]
  have hgram (i j : Fin 2) := hy.gram_rpow_integral_le_on_epsilon_band hS hK hg ha hTb
    hflow hcarrier hδ ⟨hε.1, hε1⟩ hsmall hr ht hp i j
  have h00 : (∫ x, (A x - 1) ^ 2 ∂ν) ≤ E := by
    simpa only [A, g, ν, E, ite_true, Real.rpow_two, sq_abs] using hgram 0 0
  have h11 : (∫ x, (C x - 1) ^ 2 ∂ν) ≤ E := by
    simpa only [C, g, ν, E, ite_true, Real.rpow_two, sq_abs] using hgram 1 1
  have h01 : (∫ x, B x ^ 2 ∂ν) ≤ E := by
    simpa only [B, g, ν, E, show (0 : Fin 2) ≠ 1 by decide, ite_false, sub_zero,
      Real.rpow_two, sq_abs] using hgram 0 1
  have he (x : M) : regularizedOrderedTwoJacobian S.base.metric y 0 t x = D x := by
    dsimp only [regularizedOrderedTwoJacobian]
    rw [normSq_orderedDifferentialTensor_two_div_two_eq_gradient_gram]
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
    rfl
  have hfun : (fun x => (regularizedOrderedTwoJacobian S.base.metric y 0 t x - 1) ^ 2) =
      (fun x => (D x - 1) ^ 2) := funext fun x => by rw [he]
  have hbound : (∫ x, (D x - 1) ^ 2 ∂ν) ≤ 9 * E := by
    linarith only [hm, h00, h11, h01]
  calc
    _ = ∫ x, (D x - 1) ^ 2 ∂ν := by rw [hfun]
    _ ≤ 9 * E := hbound
    _ = _ := by dsimp only [E]; ring

/-- The positive regularization has the same derived error bound in the
original finite model. No coordinate-model or PDE transport is required. -/
theorem IsStrongSplittingMap.integral_regularized_ordered_two_jacobian_error_sq_le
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
    (∫ x, (regularizedOrderedTwoJacobian S.base.metric y β t x - 1) ^ 2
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
  let U := regularizedOrderedTwoJacobian S.base.metric y 0 t
  let V := regularizedOrderedTwoJacobian S.base.metric y β t
  let _ : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate
    (ha.trans htδ.1) (htδ.2.trans hord.2.le) hTb p
  have htime : Icc (splittingStart T δ r) (splittingEnd T δ r) ⊆ Icc a b :=
    fun u hu => ⟨ha.trans hu.1, (hu.2.trans hord.2.le).trans hTb⟩
  have hg0 : LocallySmoothOn S.base.metric (Icc a b) := hg
  have hUj := regularizedOrderedTwoJacobian_continuousOn S.base.metric y
    (hg0.mono htime) hy.smooth 0
  have hVj := regularizedOrderedTwoJacobian_continuousOn S.base.metric y
    (hg0.mono htime) hy.smooth β
  have hUc : Continuous U := continuousOn_univ.mp (hUj.uncurry_left t htδ)
  have hVc : Continuous V := continuousOn_univ.mp (hVj.uncurry_left t htδ)
  have hiU : Integrable (fun x => (U x - 1) ^ 2) ν :=
    ((hUc.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace _)
  have hiV : Integrable (fun x => (V x - 1) ^ 2) ν :=
    ((hVc.sub continuous_const).pow 2).integrable_of_hasCompactSupport (μ := ν)
      (HasCompactSupport.of_compactSpace _)
  have hdiff (x : M) : V x - U x ∈ Icc (0 : ℝ) β :=
    regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc S.base.metric y hβ t x
  have hpoint (x : M) : (V x - 1) ^ 2 ≤ 2 * (U x - 1) ^ 2 + 2 * β ^ 2 := by
    have hd2 := (sq_le_sq₀ (hdiff x).1 hβ).mpr (hdiff x).2
    nlinarith only [hd2, sq_nonneg ((U x - 1) - (V x - U x))]
  have hiC : Integrable (fun _ : M => 2 * β ^ 2) ν := integrable_const _
  have hh := integral_mono hiV ((hiU.const_mul 2).add hiC) hpoint
  change (∫ x, (V x - 1) ^ 2 ∂ν) ≤
    ∫ x, 2 * (U x - 1) ^ 2 + 2 * β ^ 2 ∂ν at hh
  rw [integral_add (hiU.const_mul 2) hiC, integral_const_mul] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  have hbase := hy.integral_ordered_two_jacobian_error_sq_le_on_epsilon_band
    hS hK hg ha hTb hflow hcarrier hδ hε hsmall hr ht
  change (∫ x, (U x - 1) ^ 2 ∂ν) ≤ _ at hbase
  change (∫ x, (V x - 1) ^ 2 ∂ν) ≤ _
  linarith only [hh, hbase]
end ActualCoordinates
end RicciFlow.Bamler.Structure
