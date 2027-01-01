/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenPrefixDropHeat
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenCostWindow
import RicciFlow.Analysis.Heat.Evolving.ConjugateResidualIdentity
import RicciFlow.Geometry.Flow.RicciFlow.SolutionInterval

/-! # Prefix drops for `k` splitting coordinates

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_R_omega_n2_omega`
(line 6575) and `Cl_rprime_A_b` (line 6774ff.). This file proves the frozen child
`SplitPrefixDropStatementGen E n` of `Prop173FloorSelectionGenCostWindow`
(`splitPrefixDropStatementGen_holds`), hence, with
`splitScaleStaticCostWindowGen_of_prefixDrop`, the cost-window statement
(`splitScaleStaticCostWindowGen_holds`).

The reusable band statement is `splitPrefixRegularized_window_gen`: on an original row, for
the conjugate kernel based at `(x, t)`, `t ∈ [-2, -1]`, every window `[s, d]`,
`-4 ≤ s < d < t`, every prefix length `l` and every regularization `b > 0`, the regularized
prefix Jacobian `u_b = (|ω_l|² + b²)^{1/2}` satisfies

* `∫_s^d ∫ □ u_b dν = ∫ u_b dν_d - ∫ u_b dν_s`;
* `∫_s^d ∫ □ u_b dν ≤ 4 ∫_s^d ∫ W_l dν`;
* `∫_s^d ∫ |□ u_b| dν ≤ 8 ∫_s^d ∫ W_l dν + (∫ u_b dν_s - ∫ u_b dν_d)`,

where `□ u_b` is `splitPrefixHeatResidualGen` (the within derivative on the splitting band)
and `W_l = splitHessianSummandGen`. The child follows by letting `b → 0`
(`0 ≤ u_b - |ω_l| ≤ b`).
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

/-! ## Objects -/

/-- The regularized `l`-prefix Jacobian `(|ω_l|² + b²)^{1/2}` of the splitting coordinates. -/
def splitPrefixRegularizedJacobianGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1)) (b : ℝ) : ℝ → X.data.M → ℝ :=
  regularizedPrefixJacobianGen X.data.S.base.metric (splitPrefixCoordinatesGen y l) b

/-- Its heat residual `□ u_b = ∂_v u_b - Δ u_b`, with the time derivative taken within the
splitting band `[-δ⁻¹, -δ]`. -/
def splitPrefixHeatResidualGen {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (δ : ℝ) (l : Fin (k + 1)) (b v : ℝ) (z : X.data.M) : ℝ :=
  derivWithin (fun r => splitPrefixRegularizedJacobianGen X y l b r z)
      (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)) v -
    sliceLaplacian X.data.S.base.metric v (splitPrefixRegularizedJacobianGen X y l b v) z

/-- At `b = 0` the regularized Jacobian is `|ω_l|`. -/
theorem splitPrefixJacobianGen_eq_regularized_zero {k : ℕ} (X : ClosedUnitRicciSource.{u} E)
    (y : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1)) (v : ℝ) (z : X.data.M) :
    splitPrefixJacobianGen X y l v z = splitPrefixRegularizedJacobianGen X y l 0 v z := by
  rw [splitPrefixRegularizedJacobianGen, regularizedPrefixJacobianGen_zero]
  rfl

/-- Reindexing a prefix sum over `Fin k` as a sum over `Fin l`. -/
theorem sum_ite_lt_eq_sum_castLE_gen {k : ℕ} (l : Fin (k + 1)) (F : Fin k → ℝ) :
    (∑ i : Fin k, if i.val < l.val then F i else 0) =
      ∑ j : Fin l.val, F (Fin.castLE (Nat.le_of_lt_succ l.isLt) j) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ => Fin.castLE (Nat.le_of_lt_succ l.isLt) j) ?_ ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]
    exact j.isLt
  · intro a _ c _ h
    exact Fin.ext (by simpa only [Fin.val_castLE] using congrArg Fin.val h)
  · intro i hi
    exact ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    rfl

/-- The `l`-th summand of the Hessian weight is the generic `l`-coordinate majorant of the
prefix coordinates. -/
theorem splitHessianSummandGen_eq_prefixHessianWeightGen {k : ℕ}
    (X : ClosedUnitRicciSource.{u} E) (y : Fin k → ℝ → X.data.M → ℝ) (l : Fin (k + 1))
    (v : ℝ) (z : X.data.M) :
    splitHessianSummandGen X y l v z = prefixHessianWeightGen (X.data.S.base.metric v)
      (fun j => splitPrefixCoordinatesGen y l j v) z := by
  unfold splitHessianSummandGen prefixHessianWeightGen
  by_cases h : 2 ≤ l.val
  · simp only [h, ↓reduceIte]
    rw [sum_ite_lt_eq_sum_castLE_gen l, sum_ite_lt_eq_sum_castLE_gen l]
    rfl
  · simp only [h, ↓reduceIte]

/-! ## The band statement -/

/-- **Two-sided band bound for the regularized `l`-prefix Jacobian.** On an original row
(`δ ≤ 1/512`), for the conjugate kernel based at `(x, t)`, `t ∈ [-2, -1]`, every window
`-4 ≤ s < d < t`, prefix length `l` and `b > 0`: the window identity
`∫∫ □ u_b = ∫ u_b dν_d - ∫ u_b dν_s`, the bound `∫∫ □ u_b ≤ 4 ∫∫ W_l`, and the absolute
bound `∫∫ |□ u_b| ≤ 8 ∫∫ W_l + (∫ u_b dν_s - ∫ u_b dν_d)`. -/
theorem splitPrefixRegularized_window_gen (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (x : X.data.M) {s d : ℝ} (hs : -4 ≤ s)
    (hsd : s < d) (hdt : d < t) (l : Fin (k + 1)) {b : ℝ} (hb : 0 < b) :
    ((∫ v in s..d, ∫ z, splitPrefixHeatResidualGen X y δ l b v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) =
      (∫ z, splitPrefixRegularizedJacobianGen X y l b d z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x d) -
      ∫ z, splitPrefixRegularizedJacobianGen X y l b s z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x s) ∧
    ((∫ v in s..d, ∫ z, splitPrefixHeatResidualGen X y δ l b v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) ≤
      4 * ∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) ∧
    ((∫ v in s..d, ∫ z, |splitPrefixHeatResidualGen X y δ l b v z|
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) ≤
      8 * (∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x v) +
      ((∫ z, splitPrefixRegularizedJacobianGen X y l b s z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x s) -
       ∫ z, splitPrefixRegularizedJacobianGen X y l b d z
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t x d)) := by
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
  -- the pointwise inequalities
  have hWeq (v : ℝ) (z : X.data.M) :
      W v z = prefixHessianWeightGen (g v) (fun j => f j v) z :=
    splitHessianSummandGen_eq_prefixHessianWeightGen X y l v z
  have hpoint (v : ℝ) (hv : v ∈ Jδ) (z : X.data.M) : R v z ≤ 4 * W v z := by
    rw [hWeq]
    exact regularizedPrefixJacobianGen_heat_le g f _ _ hJlt hRF hf hheat z v hv hb
  have hpointAbs (v : ℝ) (hv : v ∈ Jδ) (z : X.data.M) : |R v z| ≤ 8 * W v z - R v z := by
    rw [hWeq]
    exact abs_regularizedPrefixJacobianGen_heat_le g f _ _ hJlt hRF hf hheat z v hv hb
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
  have h2 : (∫ v in s..d, ∫ z, R v z ∂ν v) ≤ 4 * ∫ v in s..d, ∫ z, W v z ∂ν v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hsd.le (hit R hRc)
      ((hit W hWc).const_mul 4) fun v hv => ?_
    rw [← integral_const_mul]
    exact integral_mono (hi R hRc v hv) ((hi W hWc v hv).const_mul 4)
      fun z => hpoint v (hsub hv) z
  have hRabs : ContinuousOn (Function.uncurry fun v z => |R v z|) (Jδ ×ˢ univ) := hRc.abs
  have h3 : (∫ v in s..d, ∫ z, |R v z| ∂ν v) ≤
      8 * (∫ v in s..d, ∫ z, W v z ∂ν v) + ((∫ z, U s z ∂ν s) - ∫ z, U d z ∂ν d) := by
    have hle : (∫ v in s..d, ∫ z, |R v z| ∂ν v) ≤
        ∫ v in s..d, (8 * ∫ z, W v z ∂ν v) - ∫ z, R v z ∂ν v := by
      refine intervalIntegral.integral_mono_on hsd.le (hit _ hRabs)
        (((hit W hWc).const_mul 8).sub (hit R hRc)) fun v hv => ?_
      rw [← integral_const_mul, ← integral_sub ((hi W hWc v hv).const_mul 8) (hi R hRc v hv)]
      exact integral_mono (hi _ hRabs v hv)
        (((hi W hWc v hv).const_mul 8).sub (hi R hRc v hv))
        fun z => hpointAbs v (hsub hv) z
    rw [intervalIntegral.integral_sub ((hit W hWc).const_mul 8) (hit R hRc),
      intervalIntegral.integral_const_mul, h1] at hle
    linarith only [hle]
  exact ⟨h1, h2, h3⟩

/-! ## The child -/

/-- **The prefix-drop child holds.** -/
theorem splitPrefixDropStatementGen_holds {n : ℕ} :
    SplitPrefixDropStatementGen.{u} E n := by
  intro _hdim _hn X htime δ hδ ha hJ y hy t ht x s d hs hsd hdt l
  rcases hsd.eq_or_lt with rfl | hsd
  · simp only [intervalIntegral.integral_same, mul_zero, sub_self, add_zero, le_refl]
  let g := X.data.S.base.metric
  let ν := fun v => conjugateKernelMeasure g X.kernel t x v
  let Jδ := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
  let f := splitPrefixCoordinatesGen y l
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
  have hsub : Icc s d ⊆ Jδ := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    exact ⟨by linarith only [hv.1, hs, hinv], by
      linarith only [hv.2, hdt, ht.2, hδ.2]⟩
  have hgJ : LocallySmoothOn g Jδ := hg0.mono hJa
  have hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Jδ ×ˢ (univ : Set X.data.M)) := fun i => hy.smooth _
  have hi (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ))
      (v : ℝ) (hv : v ∈ Icc s d) : Integrable (F v) (ν v) := by
    let : IsProbabilityMeasure (ν v) := hK.isProbabilityMeasure_conjugate
      (has.trans hv.1) (hv.2.trans hdt.le) ht0 x
    exact (continuousOn_univ.mp (hF.uncurry_left v (hsub hv))).integrable_of_hasCompactSupport
      (μ := ν v) (HasCompactSupport.of_compactSpace _)
  have hωc : ContinuousOn (Function.uncurry (splitPrefixJacobianGen X y l)) (Jδ ×ˢ univ) :=
    (regularizedPrefixJacobianGen_continuousOn g f hgJ hf 0).congr fun p _ =>
      splitPrefixJacobianGen_eq_regularized_zero X y l p.1 p.2
  have hsm : s ∈ Icc s d := left_mem_Icc.mpr hsd.le
  have hdm : d ∈ Icc s d := right_mem_Icc.mpr hsd.le
  have key : ∀ b : ℝ, 0 < b →
      (∫ z, splitPrefixJacobianGen X y l d z ∂ν d) -
        (∫ z, splitPrefixJacobianGen X y l s z ∂ν s) ≤
      4 * (∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v) + b := by
    intro b hb
    obtain ⟨h1, h2, -⟩ :=
      splitPrefixRegularized_window_gen X htime hδ ha hJ y hy ht x hs hsd hdt l hb
    have hUc : ContinuousOn (Function.uncurry (splitPrefixRegularizedJacobianGen X y l b))
        (Jδ ×ˢ univ) := regularizedPrefixJacobianGen_continuousOn g f hgJ hf b
    have herr (v : ℝ) (z : X.data.M) := regularizedPrefixJacobianGen_sub_mem_Icc g f hb.le v z
    have hd : (∫ z, splitPrefixJacobianGen X y l d z ∂ν d) ≤
        ∫ z, splitPrefixRegularizedJacobianGen X y l b d z ∂ν d := by
      refine integral_mono (hi _ hωc d hdm) (hi _ hUc d hdm) fun z => ?_
      have hz := (herr d z).1
      rw [splitPrefixJacobianGen_eq_regularized_zero]
      change 0 ≤ regularizedPrefixJacobianGen g f b d z - regularizedPrefixJacobianGen g f 0 d z
        at hz
      change regularizedPrefixJacobianGen g f 0 d z ≤ regularizedPrefixJacobianGen g f b d z
      linarith only [hz]
    have hs' : (∫ z, splitPrefixRegularizedJacobianGen X y l b s z ∂ν s) ≤
        (∫ z, splitPrefixJacobianGen X y l s z ∂ν s) + b := by
      let : IsProbabilityMeasure (ν s) := hK.isProbabilityMeasure_conjugate
        has (hsd.le.trans hdt.le) ht0 x
      have hcb : (∫ z, splitPrefixJacobianGen X y l s z + b ∂ν s) =
          (∫ z, splitPrefixJacobianGen X y l s z ∂ν s) + b := by
        rw [integral_add (hi _ hωc s hsm) (integrable_const b), integral_const, probReal_univ,
          one_smul]
      rw [← hcb]
      refine integral_mono (hi _ hUc s hsm) ((hi _ hωc s hsm).add (integrable_const b))
        fun z => ?_
      have hz := (herr s z).2
      rw [splitPrefixJacobianGen_eq_regularized_zero]
      change regularizedPrefixJacobianGen g f b s z - regularizedPrefixJacobianGen g f 0 s z ≤ b
        at hz
      change regularizedPrefixJacobianGen g f b s z ≤ regularizedPrefixJacobianGen g f 0 s z + b
      linarith only [hz]
    change _ = (∫ z, splitPrefixRegularizedJacobianGen X y l b d z ∂ν d) -
      ∫ z, splitPrefixRegularizedJacobianGen X y l b s z ∂ν s at h1
    change _ ≤ 4 * ∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v at h2
    linarith only [h1, h2, hd, hs']
  change 0 ≤ 4 * (∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v) +
    ((∫ z, splitPrefixJacobianGen X y l s z ∂ν s) - ∫ z, splitPrefixJacobianGen X y l d z ∂ν d)
  by_contra hcon'
  have hcon := lt_of_not_ge hcon'
  have hk := key (-(4 * (∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v) +
    ((∫ z, splitPrefixJacobianGen X y l s z ∂ν s) -
      ∫ z, splitPrefixJacobianGen X y l d z ∂ν d)) / 2) (by linarith only [hcon])
  linarith only [hk, hcon]

/-- **Cost windows for `k = n - 2` coordinates**, with the prefix-drop child discharged. -/
theorem splitScaleStaticCostWindowGen_holds {n : ℕ} :
    SplitScaleStaticCostWindowStatementGen.{u} E n :=
  splitScaleStaticCostWindowGen_of_prefixDrop splitPrefixDropStatementGen_holds

end RicciFlow.Bamler.Structure
