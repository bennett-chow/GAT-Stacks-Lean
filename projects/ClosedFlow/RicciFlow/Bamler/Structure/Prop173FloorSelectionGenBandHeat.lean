/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenBandHeatAlgebra
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenPrefixDrop
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramStepChildren
import RicciFlow.Analysis.Heat.Evolving.ResidualEvolutionL1
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionDeviationStability

/-! # The band heat error of a prefix Jacobian by the stopping cost

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_R_omega_n2_omega`
(line 6575) and `Cl_rprime_A_b` (line 6774ff.). This file proves the frozen child
`SplitPrefixBandHeatErrorStatementGen E n` of `Prop173FloorSelectionGenGramStep`
(`splitPrefixBandHeatErrorStatementGen_holds`).

* `splitPrefixRegularized_abs_window_sharp_gen`: on an original row, for `b > 0`,
  `∫∫ |□ u_b| ≤ 4 ∫∫ W_m + (∫ u_b dν_s - ∫ u_b dν_e)`, from the sharp pointwise bound
  `|□ u_b| ≤ 4 W_m - □ u_b` (`abs_regularizedPrefixJacobianGen_heat_le_sharp`);
* `splitStoppingCostGen_ge_prefix_gen`: `4 ∫∫ W_m + drop_m ≤ splitStoppingCostGen`, since the
  scalar term is nonnegative and `4 ∫∫ W_l + drop_l ≥ 0` for every `l`
  (`splitPrefixDropStatementGen_holds`);
* the child: the Duhamel band estimate `conjugate_deviation_band_le_length_mul_heat_residual`,
  restriction of the residual to the larger window, and `b → 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Metric.Family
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

/-- **Sharp absolute band bound for the regularized `l`-prefix Jacobian.** On an original row
(`δ ≤ 1/512`), for the conjugate kernel based at `(x, t)`, `t ∈ [-2, -1]`, every window
`-4 ≤ s < d < t`, prefix length `l` and `b > 0`:
`∫∫ |□ u_b| ≤ 4 ∫∫ W_l + (∫ u_b dν_s - ∫ u_b dν_d)`. -/
theorem splitPrefixRegularized_abs_window_sharp_gen (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (x : X.data.M) {s d : ℝ} (hs : -4 ≤ s)
    (hsd : s < d) (hdt : d < t) (l : Fin (k + 1)) {b : ℝ} (hb : 0 < b) :
    (∫ v in s..d, ∫ z, |splitPrefixHeatResidualGen X y δ l b v z|
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) ≤
      4 * (∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) +
      ((∫ z, splitPrefixRegularizedJacobianGen X y l b s z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x s) -
       ∫ z, splitPrefixRegularizedJacobianGen X y l b d z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x d) := by
  let g := X.data.S.base.metric
  let ν := fun v => conjugateKernelMeasure g X.kernel t x v
  let Jδ := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
  let f := splitPrefixCoordinatesGen y l
  let U := splitPrefixRegularizedJacobianGen X y l b
  let R := splitPrefixHeatResidualGen X y δ l b
  let W := splitHessianSummandGen X y l
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hg0 : LocallySmoothOn g (Icc X.kernelStart 0) := hg
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier :=
    hJ.trans X.domain.regular_subset
  have hinv : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have has : X.kernelStart ≤ s := by linarith only [haδ, hinv, hs]
  have hJa : Jδ ⊆ Icc X.kernelStart 0 := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc] at hv
    exact ⟨haδ.trans hv.1, by linarith only [hv.2, hδ.1]⟩
  have hJlt : splittingStart 0 δ 1 < splittingEnd 0 δ 1 :=
    (splitting_time_order (T := (0 : ℝ)) hδ.1 (by linarith only [hδ.2])
      (by norm_num : (0 : ℝ) < 1)).1
  have hsub : Icc s d ⊆ Jδ := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    exact ⟨by linarith only [hv.1, hs, hinv], by
      linarith only [hv.2, hdt, ht.2, hδ.2]⟩
  have hgJ : LocallySmoothOn g Jδ := hg0.mono hJa
  have hRF : RicciFlow.Geometry.Flow.IsRicciFlowOn g Jδ :=
    X.data.isSolution.isRicciFlowOn_Icc hgJ (hJa.trans hcarrier)
      (Ioo_subset_Icc_self.trans (hJa.trans hJ))
  have hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Jδ ×ˢ (univ : Set X.data.M)) := fun i => hy.smooth _
  have hheat : ∀ i v, v ∈ Jδ → ∀ z : X.data.M,
      HasDerivWithinAt (fun r => f i r z)
        (laplacian (LeviCivita (g v)) (g v) (f i v) z) Jδ v :=
    fun i v hv z => hy.heat _ v hv z
  have hU : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry U) (Jδ ×ˢ univ) :=
    regularizedPrefixJacobianGen_contMDiffOn g f hgJ hf hb
  have hRc : ContinuousOn (Function.uncurry R) (Jδ ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hJlt) hgJ.contMDiffOn
      hU).continuousOn
  -- continuity of the Hessian summand
  have hmetricJ := hg.contMDiffOn.mono (prod_mono hJa Subset.rfl)
  have hhess (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hJlt)
      hmetricJ (X.data.isSolution.smoothMetric.metricTensor_cont.mono (hJa.trans hcarrier))
      (y i) (hy.smooth i)
  have hgrad (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetricJ
      (hy.smooth i)).continuousOn.sqrt
  have hWc : ContinuousOn (Function.uncurry W) (Jδ ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => if 2 ≤ l.val then
      (∑ i : Fin k, if i.val < l.val then
        normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2) else 0) *
      (∑ i : Fin k, if i.val < l.val then
        Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2) ^ (l.val - 2) else 0)
      else 0) (Jδ ×ˢ univ)
    refine continuousOn_ite_zero _ fun _ => ContinuousOn.mul ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact hhess i
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact (hgrad i).pow _
  -- the sharp pointwise inequality
  have hWeq (v : ℝ) (z : X.data.M) :
      W v z = prefixHessianWeightGen (g v) (fun j => f j v) z :=
    splitHessianSummandGen_eq_prefixHessianWeightGen X y l v z
  have hpointAbs (v : ℝ) (hv : v ∈ Jδ) (z : X.data.M) : |R v z| ≤ 4 * W v z - R v z := by
    rw [hWeq]
    exact abs_regularizedPrefixJacobianGen_heat_le_sharp g f _ _ hJlt hRF hf hheat z v hv hb
  -- integrability
  have htime' : Icc s d ⊆ Icc X.kernelStart t := Icc_subset_Icc has hdt.le
  have haT : X.kernelStart < t := has.trans_lt (hsd.trans hdt)
  have hi (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ))
      (v : ℝ) (hv : v ∈ Icc s d) : Integrable (F v) (ν v) := by
    let : IsProbabilityMeasure (ν v) := hK.isProbabilityMeasure_conjugate
      (htime' hv).1 (htime' hv).2 ht0 x
    exact (continuousOn_univ.mp (hF.uncurry_left v (hsub hv))).integrable_of_hasCompactSupport
      (μ := ν v) (HasCompactSupport.of_compactSpace _)
  have hit (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ)) :
      IntervalIntegrable (fun v => ∫ z, F v z ∂ν v) volume s d :=
    (hK.continuousOn_conjugate_moving_integral hg haT ht0 x htime' F
      (hF.mono (prod_mono hsub Subset.rfl))).intervalIntegrable_of_Icc
        (μ := volume) hsd.le
  -- the window identity
  have h1 : (∫ v in s..d, ∫ z, R v z ∂ν v) = (∫ z, U d z ∂ν d) - ∫ z, U s z ∂ν s :=
    conjugate_integral_heat_residual_eq_sub hK hg has hsd hdt ht0 hJlt hJa hsub x U hU
  have hRabs : ContinuousOn (Function.uncurry fun v z => |R v z|) (Jδ ×ˢ univ) := hRc.abs
  have hle : (∫ v in s..d, ∫ z, |R v z| ∂ν v) ≤
      ∫ v in s..d, (4 * ∫ z, W v z ∂ν v) - ∫ z, R v z ∂ν v := by
    refine intervalIntegral.integral_mono_on hsd.le (hit _ hRabs)
      (((hit W hWc).const_mul 4).sub (hit R hRc)) fun v hv => ?_
    rw [← integral_const_mul, ← integral_sub ((hi W hWc v hv).const_mul 4) (hi R hRc v hv)]
    exact integral_mono (hi _ hRabs v hv)
      (((hi W hWc v hv).const_mul 4).sub (hi R hRc v hv))
      fun z => hpointAbs v (hsub hv) z
  rw [intervalIntegral.integral_sub ((hit W hWc).const_mul 4) (hit R hRc),
    intervalIntegral.integral_const_mul, h1] at hle
  change (∫ v in s..d, ∫ z, |R v z| ∂ν v) ≤
    4 * (∫ v in s..d, ∫ z, W v z ∂ν v) + ((∫ z, U s z ∂ν s) - ∫ z, U d z ∂ν d)
  linarith only [hle]

/-- **The stopping cost dominates one prefix.** On an original row, for every window
`-4 ≤ s ≤ e < t` and prefix length `m`, `4 ∫∫ W_m + (∫ |ω_m| dν_s - ∫ |ω_m| dν_e)` is at
most `splitStoppingCostGen` on `[s, e]`. -/
theorem splitStoppingCostGen_ge_prefix_gen {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hn : 2 ≤ n) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (y : Fin (n - 2) → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (x : X.data.M) {s e : ℝ} (hs : -4 ≤ s)
    (hse : s ≤ e) (het : e < t) (m : Fin (n - 2 + 1)) :
    4 * (∫ v in s..e, ∫ z, splitHessianSummandGen X y m v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) +
      ((∫ z, splitPrefixJacobianGen X y m s z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x s) -
       ∫ z, splitPrefixJacobianGen X y m e z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x e) ≤
      splitStoppingCostGen X y t x s e := by
  let g := X.data.S.base.metric
  let ν := fun v => conjugateKernelMeasure g X.kernel t x v
  let Jδ := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier :=
    hJ.trans X.domain.regular_subset
  have hinv : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have has : X.kernelStart ≤ s := by linarith only [haδ, hinv, hs]
  have hat : X.kernelStart < t := has.trans_lt (hse.trans_lt het)
  have hJa : Jδ ⊆ Icc X.kernelStart 0 := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc] at hv
    exact ⟨haδ.trans hv.1, by linarith only [hv.2, hδ.1]⟩
  have hJlt : splittingStart 0 δ 1 < splittingEnd 0 δ 1 :=
    (splitting_time_order (T := (0 : ℝ)) hδ.1 (by linarith only [hδ.2])
      (by norm_num : (0 : ℝ) < 1)).1
  have hsub : Icc s e ⊆ Jδ := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    exact ⟨by linarith only [hv.1, hs, hinv], by
      linarith only [hv.2, het, ht.2, hδ.2]⟩
  have hWt : Icc s e ⊆ Icc X.kernelStart t := Icc_subset_Icc has het.le
  have hmetricJ := hg.contMDiffOn.mono (prod_mono hJa Subset.rfl)
  have hhess (i : Fin (n - 2)) : ContinuousOn (fun z : ℝ × X.data.M =>
      normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hJlt)
      hmetricJ (X.data.isSolution.smoothMetric.metricTensor_cont.mono (hJa.trans hcarrier))
      (y i) (hy.smooth i)
  have hgrad (i : Fin (n - 2)) : ContinuousOn (fun z : ℝ × X.data.M =>
      Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetricJ
      (hy.smooth i)).continuousOn.sqrt
  have hHc (l : Fin (n - 2 + 1)) :
      ContinuousOn (Function.uncurry (splitHessianSummandGen X y l)) (Jδ ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => if 2 ≤ l.val then
      (∑ i : Fin (n - 2), if i.val < l.val then
        normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2) else 0) *
      (∑ i : Fin (n - 2), if i.val < l.val then
        Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2) ^ (l.val - 2) else 0)
      else 0) (Jδ ×ˢ univ)
    refine continuousOn_ite_zero _ fun _ => ContinuousOn.mul ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact hhess i
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact (hgrad i).pow _
  have hint (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ))
      (v : ℝ) (hv : v ∈ Icc s e) : Integrable (F v) (ν v) := by
    let : IsProbabilityMeasure (ν v) :=
      hK.isProbabilityMeasure_conjugate (hWt hv).1 (hWt hv).2 ht0 x
    exact (continuousOn_univ.mp (hF.uncurry_left v (hsub hv))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmov (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ)) :
      IntervalIntegrable (fun v => ∫ z, F v z ∂ν v) volume s e :=
    (hK.continuousOn_conjugate_moving_integral hg hat ht0 x hWt F
      (hF.mono (prod_mono hsub Subset.rfl))).intervalIntegrable_of_Icc hse
  -- the scalar term is nonnegative
  have hscalar : 0 ≤ ∫ v in s..e, ∫ z, |metricScalarAt (g v) z| *
      splitPrefixJacobianGen X y (Fin.last (n - 2)) v z ∂ν v :=
    intervalIntegral.integral_nonneg hse fun v _ =>
      integral_nonneg fun z => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  -- the Hessian term splits over the prefixes
  have hsplit : (∫ v in s..e, ∫ z, splitHessianWeightGen X y v z ∂ν v) =
      ∑ l : Fin (n - 2 + 1), ∫ v in s..e, ∫ z, splitHessianSummandGen X y l v z ∂ν v := by
    have h1 : (∫ v in s..e, ∫ z, splitHessianWeightGen X y v z ∂ν v) =
        ∫ v in s..e, ∑ l : Fin (n - 2 + 1), ∫ z, splitHessianSummandGen X y l v z ∂ν v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hse] at hv
      simp only [splitHessianWeightGen_eq_sum]
      exact integral_finsetSum _ fun l _ => hint _ (hHc l) v hv
    rw [h1, intervalIntegral.integral_finsetSum fun l _ => hmov _ (hHc l)]
  -- every prefix contributes a nonnegative amount
  let A : Fin (n - 2 + 1) → ℝ := fun l => ∫ v in s..e, ∫ z, splitHessianSummandGen X y l v z ∂ν v
  let D : Fin (n - 2 + 1) → ℝ := fun l => (∫ z, splitPrefixJacobianGen X y l s z ∂ν s) -
    ∫ z, splitPrefixJacobianGen X y l e z ∂ν e
  have hl (l : Fin (n - 2 + 1)) : 0 ≤ 4 * A l + D l :=
    splitPrefixDropStatementGen_holds (E := E) (n := n) hdim hn X htime δ
      hδ ha hJ y hy t ht x s e hs hse het l
  have hrest := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ.erase m) => hl l
  have hsum := Finset.add_sum_erase Finset.univ (fun l => 4 * A l + D l) (Finset.mem_univ m)
  have htot : (∑ l, (4 * A l + D l)) = 4 * (∑ l, A l) + ∑ l, D l := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcost : splitStoppingCostGen X y t x s e =
      (∫ v in s..e, ∫ z, |metricScalarAt (g v) z| *
        splitPrefixJacobianGen X y (Fin.last (n - 2)) v z ∂ν v) +
      4 * (∫ v in s..e, ∫ z, splitHessianWeightGen X y v z ∂ν v) +
      ∑ l : Fin (n - 2 + 1), ((∫ z, splitPrefixJacobianGen X y l s z ∂ν s) -
        ∫ z, splitPrefixJacobianGen X y l e z ∂ν e) := rfl
  rw [hcost, hsplit]
  change 4 * A m + D m ≤ (∫ v in s..e, ∫ z, |metricScalarAt (g v) z| *
      splitPrefixJacobianGen X y (Fin.last (n - 2)) v z ∂ν v) + 4 * (∑ l, A l) + ∑ l, D l
  linarith only [hscalar, hsum, hrest, htot]

/-- **The band heat-error child holds.** -/
theorem splitPrefixBandHeatErrorStatementGen_holds {n : ℕ} :
    SplitPrefixBandHeatErrorStatementGen.{u} E n := by
  intro hdim hn X htime δ hδ ha hJ y hy t ht q s c d e hs hsc hcd hde het m
  rcases hcd.eq_or_lt with rfl | hcd'
  · simp only [intervalIntegral.integral_same, sub_self, zero_mul, le_refl]
  have hsd : s < d := hsc.trans_lt hcd'
  have hse : s < e := hsd.trans_le hde
  have hdt : d < t := hde.trans_lt het
  let g := X.data.S.base.metric
  let ν := fun v => conjugateKernelMeasure g X.kernel t q v
  let Jδ := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
  let f := splitPrefixCoordinatesGen y m
  have hK : IsEvolvingHeatKernel g X.kernelStart 0 X.kernel := by
    simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hg0 : LocallySmoothOn g (Icc X.kernelStart 0) := hg
  have hinv : 512 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : X.kernelStart ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have has : X.kernelStart ≤ s := by linarith only [haδ, hinv, hs]
  have hJa : Jδ ⊆ Icc X.kernelStart 0 := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc] at hv
    exact ⟨haδ.trans hv.1, by linarith only [hv.2, hδ.1]⟩
  have hsubE : Icc s e ⊆ Jδ := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    exact ⟨by linarith only [hv.1, hs, hinv], by
      linarith only [hv.2, het, ht.2, hδ.2]⟩
  have hsubD : Icc s d ⊆ Jδ := (Icc_subset_Icc le_rfl hde).trans hsubE
  have hgJ : LocallySmoothOn g Jδ := hg0.mono hJa
  have hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Jδ ×ˢ (univ : Set X.data.M)) := fun i => hy.smooth _
  have hi (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ))
      (v : ℝ) (hv : v ∈ Icc s e) : Integrable (F v) (ν v) := by
    let : IsProbabilityMeasure (ν v) := hK.isProbabilityMeasure_conjugate
      (has.trans hv.1) (hv.2.trans het.le) ht0 q
    exact (continuousOn_univ.mp (hF.uncurry_left v (hsubE hv))).integrable_of_hasCompactSupport
      (μ := ν v) (HasCompactSupport.of_compactSpace _)
  have hsm : s ∈ Icc s e := left_mem_Icc.mpr hse.le
  have hem : e ∈ Icc s e := right_mem_Icc.mpr hse.le
  let U0 := splitPrefixRegularizedJacobianGen X y m 0
  have hω : splitPrefixJacobianGen X y m = U0 :=
    funext fun v => funext fun z => splitPrefixJacobianGen_eq_regularized_zero X y m v z
  have hU0c : ContinuousOn (Function.uncurry U0) (Jδ ×ˢ univ) :=
    regularizedPrefixJacobianGen_continuousOn g f hgJ hf 0
  have hcost := splitStoppingCostGen_ge_prefix_gen hdim hn X htime hδ ha hJ y hy ht q hs
    hse.le het m
  rw [hω] at hcost ⊢
  set cost := splitStoppingCostGen X y t q s e with hcostdef
  let errorBand := fun U : ℝ → X.data.M → ℝ =>
    ∫ v in c..d, ∫ z, |U v z - kernelEvolution g X.kernel s (U s) v z| ∂ν v
  have hL : 0 ≤ d - c := sub_nonneg.mpr hcd
  have happrox (b : ℝ) (hb : 0 < b) : errorBand U0 ≤ (d - c) * cost + b * (2 * (d - c)) := by
    let U := splitPrefixRegularizedJacobianGen X y m b
    have hU : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry U) (Jδ ×ˢ univ) :=
      regularizedPrefixJacobianGen_contMDiffOn g f hgJ hf hb
    have hUc : ContinuousOn (Function.uncurry U) (Jδ ×ˢ univ) :=
      regularizedPrefixJacobianGen_continuousOn g f hgJ hf b
    have herr (v : ℝ) (z : X.data.M) : U v z - U0 v z ∈ Icc (0 : ℝ) b :=
      regularizedPrefixJacobianGen_sub_mem_Icc g f hb.le v z
    -- regularization
    have hstab : errorBand U0 ≤ errorBand U + b * (d - c) :=
      conjugate_deviation_band_le_regularized_add_error hK hg has hsd hsc hcd hdt ht0 q U0 U
        (hU0c.mono (prod_mono hsubD Subset.rfl)) (hUc.mono (prod_mono hsubD Subset.rfl))
        fun v _ z => herr v z
    -- Duhamel
    have hdev := conjugate_deviation_band_le_length_mul_heat_residual hK hg has hsc hcd
      hdt ht0 q U (hU.mono (prod_mono hsubD Subset.rfl))
    -- restriction to the larger window
    have hmono := integral_abs_heat_residualWithin_mono_subband hK hg has le_rfl hsd.le hde
      het ht0 q U (hU.mono (prod_mono hsubE Subset.rfl))
    have hJs := (hsubE hsm).1
    have hJe := (hsubE hem).2
    have heq : (∫ v in s..e, ∫ z, |derivWithin (fun r => U r z) (Icc s e) v -
        laplacian (LeviCivita (g v)) (g v) (U v) z| ∂ν v) =
        ∫ v in s..e, ∫ z, |splitPrefixHeatResidualGen X y δ m b v z| ∂ν v := by
      apply intervalIntegral.integral_congr_Ioo_of_le hse.le
      intro v hv
      apply integral_congr_ae
      filter_upwards with z
      simp only [splitPrefixHeatResidualGen, sliceLaplacian]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hv.1 hv.2),
        derivWithin_of_mem_nhds (Icc_mem_nhds (hJs.trans_lt hv.1) (hv.2.trans_le hJe))]
    -- the sharp window bound
    have hwin := splitPrefixRegularized_abs_window_sharp_gen X htime hδ ha hJ y hy ht q hs
      hse het m hb
    -- regularization error at the endpoints
    have he' : (∫ z, U0 e z ∂ν e) ≤ ∫ z, U e z ∂ν e :=
      integral_mono (hi _ hU0c e hem) (hi _ hUc e hem) fun z => by
        linarith only [(herr e z).1]
    have hs' : (∫ z, U s z ∂ν s) ≤ (∫ z, U0 s z ∂ν s) + b := by
      let : IsProbabilityMeasure (ν s) := hK.isProbabilityMeasure_conjugate
        has (hse.le.trans het.le) ht0 q
      have hcb : (∫ z, U0 s z + b ∂ν s) = (∫ z, U0 s z ∂ν s) + b := by
        rw [integral_add (hi _ hU0c s hsm) (integrable_const b), integral_const, probReal_univ,
          one_smul]
      rw [← hcb]
      exact integral_mono (hi _ hUc s hsm) ((hi _ hU0c s hsm).add (integrable_const b))
        fun z => by linarith only [(herr s z).2]
    change _ ≤ 4 * (∫ v in s..e, ∫ z, splitHessianSummandGen X y m v z ∂ν v) +
      ((∫ z, U s z ∂ν s) - ∫ z, U e z ∂ν e) at hwin
    change 4 * (∫ v in s..e, ∫ z, splitHessianSummandGen X y m v z ∂ν v) +
      ((∫ z, U0 s z ∂ν s) - ∫ z, U0 e z ∂ν e) ≤ cost at hcost
    have hres : (∫ v in s..d, ∫ z, |derivWithin (fun r => U r z) (Icc s d) v -
        sliceLaplacian g v (U v) z| ∂ν v) ≤ cost + b := by
      have h := hmono
      dsimp only at h
      change _ ≤ ∫ v in s..e, ∫ z, |derivWithin (fun r => U r z) (Icc s e) v -
        laplacian (LeviCivita (g v)) (g v) (U v) z| ∂ν v at h
      rw [heq] at h
      exact h.trans (by linarith only [hwin, hcost, hs', he'])
    change errorBand U ≤ (d - c) * _ at hdev
    have h2 := hdev.trans (mul_le_mul_of_nonneg_left hres hL)
    nlinarith only [hstab, h2, hL]
  have hc : Continuous (fun b : ℝ => (d - c) * cost + b * (2 * (d - c))) := by fun_prop
  have hlim := hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hh := ge_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin
    (fun b hb => happrox b hb))
  simpa only [zero_mul, add_zero] using hh

end RicciFlow.Bamler.Structure
