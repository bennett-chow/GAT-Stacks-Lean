/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenScaleStatic
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStartup

/-! # Cost windows for `k = n - 2` coordinates over one prefix-drop child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rprime_A_b` (line 6774ff.) and the
proof of `Lem_R_omega_n2_omega` (line 6575). This file proves
`SplitScaleStaticCostWindowStatementGen E n` of `Prop173FloorSelectionGenScaleStatic`
(`splitScaleStaticCostWindowGen_of_prefixDrop`) over one named child,
`SplitPrefixDropStatementGen`: for each prefix length `l`, the endpoint drop of `∫ |ω_l| dν`
on a window is at least `-4 ×` the integral of the `l`-th Hessian majorant
`splitHessianSummandGen` (the `l`-th summand of `splitHessianWeightGen`).

The assembly is the `k`-coordinate form of `stopping_cost_mono_subwindow` and
`scalar_stopping_integral_le_stopping_cost` (dimension four, `SlicingStoppingCostWindows`):
the scalar integrand `|R| |ω_k|` is nonnegative and jointly continuous on the window, so its
time integral only grows from `[t - ε r², t - ε r² / 2]` to `[t - r², t - σ r²]`; the Hessian
weight is the sum of the summands (`splitHessianWeightGen_eq_sum`), the time integral is
linear over continuous integrands, and the child summed over `l` makes the Hessian and drop
part of `splitStoppingCostGen` nonnegative.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator DifferentialGeometry.Tensor0SBundle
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

/-! ## The `l`-th Hessian majorant -/

/-- The `l`-th summand of `splitHessianWeightGen`: for `l ≥ 2`,
`(Σ_{i<l} |∇² y_i|²)(Σ_{i<l} |∇ y_i|^{l-2})`, and `0` for `l = 0, 1`. -/
def splitHessianSummandGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1)) (t : ℝ) (x : X.data.M) : ℝ :=
  if 2 ≤ l.val then
    (∑ i : Fin k, if i.val < l.val then
      normSq0S (X.data.S.base.metric t) x 2 (hessTensorAt (X.data.S.base.metric t) (y i t) x)
      else 0) *
    (∑ i : Fin k, if i.val < l.val then
      Real.sqrt (normGradSqFun (X.data.S.base.metric t) (y i t) x) ^ (l.val - 2) else 0)
  else 0

/-- The Hessian weight is the sum of its prefix summands. -/
theorem splitHessianWeightGen_eq_sum {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (t : ℝ) (x : X.data.M) :
    splitHessianWeightGen X y t x = ∑ l : Fin (k + 1), splitHessianSummandGen X y l t x :=
  rfl

/-! ## The child -/

/-- **Child (prefix drops).** On an original row with tolerance `δ ≤ 1/512`, for the
conjugate kernel based at `(x, t)`, `t ∈ [-2, -1]`, every window `[s, d]` with
`-4 ≤ s ≤ d < t` and every prefix length `l = 0, …, k` (`k = n - 2`), the endpoint drop
`∫ |ω_l| dν_s - ∫ |ω_l| dν_d` is at least `-4 ∫_s^d ∫ W_l dν`, where `W_l` is the `l`-th
Hessian majorant `splitHessianSummandGen`.

Why true: the window lies in `[-4, -1/2] ⊆ [-δ⁻¹, -δ]`, where every `y_i` is smooth and
caloric (`IsStrongSplittingMap.smooth`, `.heat`) and the row is regular, so all integrands
are continuous and all integrals finite. For `l = 0`, `|ω_0| = 1` and both `ν_s`, `ν_d` are
probability measures, so the drop is `0`. For `l ≥ 1`, `d/dv ∫ u dν_v = ∫ □ u dν_v`
(`□ = ∂_v - Δ`, conjugate heat kernel). Under Ricci flow the `dy_i` satisfy `□ dy_i = 0`
(Bochner; the Ricci terms cancel against `∂_v g⁻¹`), so for `ω_l = dy_0 ∧ … ∧ dy_{l-1}`,
`□ ω_l = -2 Σ_{i<j<l} Σ_p (… ∧ ∇_p dy_i ∧ … ∧ ∇_p dy_j ∧ …)`. Hadamard's inequality
(`|α_1 ∧ … ∧ α_l| ≤ Π |α_m|` for the Gram norm `|ω_l| = (det Gram)^{1/2}`, the convention
of `splitPrefixJacobianGen`) and Cauchy–Schwarz in `p` give
`|□ ω_l| ≤ 2 Σ_{i<j} a_i a_j Π_{m≠i,j} b_m` with `a_i = |∇² y_i|` (full tensor norm, the
convention of `normSq0S`) and `b_m = |∇ y_m|`. AM–GM gives
`Π_{m≠i,j} b_m ≤ (l-2)⁻¹ Σ_{m<l} b_m^{l-2}` (`l ≥ 3`; empty product `1 ≤ Σ_m b_m^0 = l`
for `l = 2`) and `Σ_{i<j} a_i a_j ≤ (l-1)/2 Σ a_i²`, so `|□ ω_l| ≤ 2 W_l` (`□ ω_1 = 0`,
`W_1 = 0`). Kato, applied to `u_b = (|ω_l|² + b²)^{1/2}`, gives `□ u_b ≤ |□ ω_l| ≤ 2 W_l`
pointwise and smoothly; integrate over `[s, d]` against `ν` and let `b → 0` (`0 ≤ u_b - |ω_l|
≤ b`). This yields the bound with `2` in place of `4`; the child states the weaker `4`.

Size: 1500–3000 lines (dimension four: the `Fin 2` regularized two-Jacobian heat
inequality and slicing charge, `ActualJacobianHeat`, `TwoCoordinateHessianHeat`,
`SlicingCharge*`, ~2500 lines, to be ported to `l` coordinates with the wedge `□` formula,
Hadamard's inequality and the AM–GM step). -/
def SplitPrefixDropStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ClosedUnitRicciSource.{u} E), X.time = 0 →
  ∀ δ ∈ Ioc (0 : ℝ) (1 / 512),
  X.kernelStart ≤ splittingStart 0 δ 1 →
  Icc X.kernelStart 0 ⊆ X.domain.regular →
  ∀ (y : Fin (n - 2) → ℝ → X.data.M → ℝ),
  IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
  ∀ t ∈ Icc (-2 : ℝ) (-1), ∀ x : X.data.M, ∀ s d : ℝ, -4 ≤ s → s ≤ d → d < t →
  ∀ l : Fin (n - 2 + 1),
  0 ≤ 4 * (∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) +
    ((∫ z, splitPrefixJacobianGen X y l s z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x s) -
     ∫ z, splitPrefixJacobianGen X y l d z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x d)

/-! ## Assembly -/

/-- **Cost windows for `k = n - 2` coordinates over the prefix-drop child.** -/
theorem splitScaleStaticCostWindowGen_of_prefixDrop {n : ℕ}
    (hdrop : SplitPrefixDropStatementGen.{u} E n) :
    SplitScaleStaticCostWindowStatementGen.{u} E n := by
  intro hdim hn
  refine ⟨1 / 512, by norm_num, ?_⟩
  intro X htime δ hδ ha hJ y hy t ht x r hr ε hε σ hσ
  have hdropX := hdrop hdim hn X htime δ hδ ha hJ y hy t ht x
  have hK : IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier :=
    hJ.trans X.domain.regular_subset
  have hinv : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have hat : X.kernelStart < t := by linarith only [haδ, hinv, ht.1]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hr0 : 0 < r := hr.1
  have hr2 : 0 < r ^ 2 := by positivity
  have hr2le : r ^ 2 ≤ 1 / 100 := by nlinarith only [hr.2, hr0]
  have hσr0 : 0 < σ * r ^ 2 := mul_pos hσ.1 hr2
  have hσr : σ * r ^ 2 ≤ ε * r ^ 2 / 2 := by nlinarith only [hσ.2, hr2]
  have hεr0 : 0 < ε * r ^ 2 := mul_pos hε.1 hr2
  have hεr1 : ε * r ^ 2 ≤ r ^ 2 := by nlinarith only [hε.2, hr2]
  have hsd : t - r ^ 2 ≤ t - σ * r ^ 2 := by linarith only [hσr, hεr1, hεr0]
  -- the bands
  let Jδ := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
  let W := Icc (t - r ^ 2) (t - σ * r ^ 2)
  have hJa : Jδ ⊆ Icc X.kernelStart 0 := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc] at hv
    exact ⟨haδ.trans hv.1, by linarith only [hv.2, hδ.1]⟩
  have hJlt : splittingStart 0 δ 1 < splittingEnd 0 δ 1 :=
    (splitting_time_order (T := (0 : ℝ)) hδ.1 (by linarith only [hδ.2])
      (by norm_num : (0 : ℝ) < 1)).1
  have hWJ : W ⊆ Jδ := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    exact ⟨by linarith only [hv.1, ht.1, hr2le, hinv], by
      linarith only [hv.2, ht.2, hσr0, hδ.2]⟩
  have hWt : W ⊆ Icc X.kernelStart t := fun v hv =>
    ⟨(hJa (hWJ hv)).1, by linarith only [hv.2, hσr0]⟩
  -- continuity on `Jδ`
  have hmetricJ := hg.contMDiffOn.mono (prod_mono hJa Subset.rfl)
  have hpair (i j : Fin (n - 2)) : ContinuousOn (fun z : ℝ × X.data.M =>
      (X.data.S.base.metric z.1).inner z.2
        (gradientFun (X.data.S.base.metric z.1) (y i z.1) z.2)
        (gradientFun (X.data.S.base.metric z.1) (y j z.1) z.2)) (Jδ ×ˢ univ) :=
    gradient_pairing_continuousOn_family X.data.S.base.metric hmetricJ (y i) (y j)
      (hy.smooth i) (hy.smooth j)
  have hωc (l : Fin (n - 2 + 1)) :
      ContinuousOn (Function.uncurry (splitPrefixJacobianGen X y l)) (Jδ ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => Real.sqrt (Matrix.of (fun i j : Fin l.val =>
      (X.data.S.base.metric z.1).inner z.2
        (gradientFun (X.data.S.base.metric z.1) (splitPrefixCoordinatesGen y l i z.1) z.2)
        (gradientFun (X.data.S.base.metric z.1) (splitPrefixCoordinatesGen y l j z.1) z.2))).det)
      (Jδ ×ˢ univ)
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact (continuousOn_finsetSum _ fun σ' _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun i _ => hpair _ _)).sqrt
  have hhess (i : Fin (n - 2)) : ContinuousOn (fun z : ℝ × X.data.M =>
      normSq0S (X.data.S.base.metric z.1) z.2 2
        (hessTensorAt (X.data.S.base.metric z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn X.data.S.base.metric (uniqueDiffOn_Icc hJlt)
      hmetricJ (X.data.isSolution.smoothMetric.metricTensor_cont.mono (hJa.trans hcarrier))
      (y i) (hy.smooth i)
  have hgrad (i : Fin (n - 2)) : ContinuousOn (fun z : ℝ × X.data.M =>
      Real.sqrt (normGradSqFun (X.data.S.base.metric z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed X.data.S.base.metric hmetricJ
      (hy.smooth i)).continuousOn.sqrt
  have hHc (l : Fin (n - 2 + 1)) :
      ContinuousOn (Function.uncurry (splitHessianSummandGen X y l)) (Jδ ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => if 2 ≤ l.val then
      (∑ i : Fin (n - 2), if i.val < l.val then
        normSq0S (X.data.S.base.metric z.1) z.2 2
          (hessTensorAt (X.data.S.base.metric z.1) (y i z.1) z.2) else 0) *
      (∑ i : Fin (n - 2), if i.val < l.val then
        Real.sqrt (normGradSqFun (X.data.S.base.metric z.1) (y i z.1) z.2) ^ (l.val - 2)
        else 0)
      else 0) (Jδ ×ˢ univ)
    refine continuousOn_ite_zero _ fun _ => ContinuousOn.mul ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact hhess i
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact (hgrad i).pow _
  have hRc : ContinuousOn (fun z : ℝ × X.data.M => metricScalarAt (X.data.S.base.metric z.1) z.2)
      (Jδ ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed X.data.S.base.metric hmetricJ).continuousOn
  have hSc : ContinuousOn (Function.uncurry (fun v z =>
      |metricScalarAt (X.data.S.base.metric v) z| *
        splitPrefixJacobianGen X y (Fin.last (n - 2)) v z)) (Jδ ×ˢ univ) :=
    hRc.abs.mul (hωc (Fin.last (n - 2)))
  -- single-time and moving facts on `W`
  have hprob (v : ℝ) (hv : v ∈ W) : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) :=
    hK.isProbabilityMeasure_conjugate (hWt hv).1 (hWt hv).2 ht0 x
  have hint (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ))
      (v : ℝ) (hv : v ∈ W) :
      Integrable (F v) (conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) := by
    let := hprob v hv
    exact (continuousOn_univ.mp (hF.uncurry_left v (hWJ hv))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmov (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ)) :
      IntervalIntegrable (fun v => ∫ z, F v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) volume
        (t - r ^ 2) (t - σ * r ^ 2) :=
    (hK.continuousOn_conjugate_moving_integral hg hat ht0 x hWt F
      (hF.mono (prod_mono hWJ Subset.rfl))).intervalIntegrable_of_Icc hsd
  -- the scalar term grows with the window
  have hscalar : (∫ v in (t - ε * r ^ 2)..(t - ε * r ^ 2 / 2), ∫ z,
      |metricScalarAt (X.data.S.base.metric v) z| *
        splitPrefixJacobianGen X y (Fin.last (n - 2)) v z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) ≤
      ∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ z,
      |metricScalarAt (X.data.S.base.metric v) z| *
        splitPrefixJacobianGen X y (Fin.last (n - 2)) v z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v := by
    refine intervalIntegral.integral_mono_interval (by linarith only [hεr1])
      (by linarith only [hεr0]) (by linarith only [hσr]) ?_ (hmov _ hSc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
    exact integral_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  -- the Hessian term splits over the prefixes
  have hsplit : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ z, splitHessianWeightGen X y v z
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) =
      ∑ l : Fin (n - 2 + 1), ∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ z,
        splitHessianSummandGen X y l v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v := by
    have h1 : (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ z, splitHessianWeightGen X y v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) =
        ∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∑ l : Fin (n - 2 + 1), ∫ z,
          splitHessianSummandGen X y l v z
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hsd] at hv
      simp only [splitHessianWeightGen_eq_sum]
      exact integral_finsetSum _ fun l _ => hint _ (hHc l) v hv
    rw [h1, intervalIntegral.integral_finsetSum fun l _ => hmov _ (hHc l)]
  -- the child, summed over the prefixes
  have hl := fun l => hdropX (t - r ^ 2) (t - σ * r ^ 2)
    (by linarith only [ht.1, hr2le]) hsd (by linarith only [hσr0]) l
  have hsum := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hl l
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcost : splitStoppingCostGen X y t x (t - r ^ 2) (t - σ * r ^ 2) =
      (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ z,
        |metricScalarAt (X.data.S.base.metric v) z| *
          splitPrefixJacobianGen X y (Fin.last (n - 2)) v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) +
      4 * (∫ v in (t - r ^ 2)..(t - σ * r ^ 2), ∫ z, splitHessianWeightGen X y v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) +
      ∑ l : Fin (n - 2 + 1), ((∫ z, splitPrefixJacobianGen X y l (t - r ^ 2) z
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x (t - r ^ 2)) -
        ∫ z, splitPrefixJacobianGen X y l (t - σ * r ^ 2) z
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x (t - σ * r ^ 2)) := rfl
  rw [hcost, hsplit]
  linarith only [hscalar, hsum]

end RicciFlow.Bamler.Structure
