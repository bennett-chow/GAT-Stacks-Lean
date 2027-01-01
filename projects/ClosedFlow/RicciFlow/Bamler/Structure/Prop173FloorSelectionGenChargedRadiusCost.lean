/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenChargedRadius

/-! # The stopping cost is at most the pole charge plus `(k + 1) β`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_Slicing` (lines
6903–6940). This file proves the regularization child
`SplitChargedRadiusCostChargeStatementGen` of `Prop173FloorSelectionGenChargedRadius`
(`splitChargedRadiusCostChargeGen_holds`), the `k`-coordinate form of
`stopping_cost_le_slicing_charge_add_two_mul`, and closes
`SplitChargedRadiusAtStopStatementGen` over the remaining two children
(`splitChargedRadiusAtStopGen_of_domination_box`).

On the window `[s, d] = [t - ρ², t - σρ²]`, which lies in the interior of both the band
`[-4, -1/2]` and the splitting band, the charge density equals
`|R| u_{k,β} + Σ_l (8 W_l - □ u_{l,β})` with the residual of the splitting band. Its
pole-kernel integral splits over the summands; the window identity
(`splitPrefixRegularized_window_gen`) turns `-∫∫ □ u_{l,β}` into the drop of `∫ u_{l,β}`, and
`|ω_l| ≤ u_{l,β} ≤ |ω_l| + β` compares this with the drop of `∫ |ω_l|`.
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

/-- **The regularization child holds.** -/
theorem splitChargedRadiusCostChargeGen_holds :
    SplitChargedRadiusCostChargeStatementGen.{u} E := by
  intro A X δ k y hrow hδ512 t ht q ρ hρ σ hσ β hβ
  obtain ⟨htime, hδpos, -, ha, hJ, -, hy, -, -⟩ := hrow
  have hδ : δ ∈ Ioc (0 : ℝ) (1 / 512) := ⟨hδpos, hδ512⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = t - ρ ^ 2 := ⟨_, rfl⟩
  obtain ⟨d, hddef⟩ : ∃ d : ℝ, d = t - σ * ρ ^ 2 := ⟨_, rfl⟩
  rw [← hsdef, ← hddef]
  have hr2 : 0 < ρ ^ 2 := pow_pos hρ.1 2
  have hρ2 : ρ ^ 2 ≤ 1 / 100 := by nlinarith only [hρ.1, hρ.2]
  have hσr : σ * ρ ^ 2 < ρ ^ 2 := mul_lt_of_lt_one_left hr2 hσ.2
  have hσr0 : 0 < σ * ρ ^ 2 := mul_pos hσ.1 hr2
  have hs4 : -4 < s := by rw [hsdef]; linarith only [ht.1, hρ2]
  have hsd : s < d := by rw [hsdef, hddef]; linarith only [hσr]
  have hdt : d < t := by rw [hddef]; linarith only [hσr0]
  have hd1 : d ≤ -1 := by rw [hddef]; linarith only [hσr0, ht.2]
  let g := X.data.S.base.metric
  let ν := fun v => conjugateKernelMeasure g X.kernel t q v
  let Jδ := Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)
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
  have has : X.kernelStart ≤ s := by linarith only [haδ, hinv, hs4]
  have hJa : Jδ ⊆ Icc X.kernelStart 0 := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc] at hv
    exact ⟨haδ.trans hv.1, by linarith only [hv.2, hδ.1]⟩
  have hJlt : splittingStart 0 δ 1 < splittingEnd 0 δ 1 :=
    (splitting_time_order (T := (0 : ℝ)) hδ.1 (by linarith only [hδ.2])
      (by norm_num : (0 : ℝ) < 1)).1
  have hsub : Icc s d ⊆ Jδ := fun v hv => by
    simp only [Jδ, splittingStart, splittingEnd, one_pow, mul_one, zero_sub, mem_Icc]
    exact ⟨by linarith only [hv.1, hs4, hinv], by
      linarith only [hv.2, hd1, hδ.2]⟩
  have hgJ : LocallySmoothOn g Jδ := hg0.mono hJa
  have hmetricJ := hg.contMDiffOn.mono (prod_mono hJa Subset.rfl)
  -- continuity on the splitting band
  have hf (l : Fin (k + 1)) : ∀ i, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (splitPrefixCoordinatesGen y l i)) (Jδ ×ˢ (univ : Set X.data.M)) :=
    fun i => hy.smooth _
  have hUs (l : Fin (k + 1)) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (splitPrefixRegularizedJacobianGen X y l β)) (Jδ ×ˢ univ) :=
    regularizedPrefixJacobianGen_contMDiffOn g (splitPrefixCoordinatesGen y l) hgJ (hf l) hβ
  have hUc (l : Fin (k + 1)) : ContinuousOn
      (Function.uncurry (splitPrefixRegularizedJacobianGen X y l β)) (Jδ ×ˢ univ) :=
    (hUs l).continuousOn
  have hResc (l : Fin (k + 1)) : ContinuousOn
      (Function.uncurry (splitPrefixHeatResidualGen X y δ l β)) (Jδ ×ˢ univ) :=
    (contMDiffOn_heat_residual_within g (uniqueDiffOn_Icc hJlt) hgJ.contMDiffOn
      (hUs l)).continuousOn
  have hωc (l : Fin (k + 1)) : ContinuousOn
      (Function.uncurry (splitPrefixJacobianGen X y l)) (Jδ ×ˢ univ) :=
    (regularizedPrefixJacobianGen_continuousOn g (splitPrefixCoordinatesGen y l) hgJ
      (hf l) 0).congr fun p _ => splitPrefixJacobianGen_eq_regularized_zero X y l p.1 p.2
  have hhess (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hJlt)
      hmetricJ (X.data.isSolution.smoothMetric.metricTensor_cont.mono (hJa.trans hcarrier))
      (y i) (hy.smooth i)
  have hgrad (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2)) (Jδ ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetricJ
      (hy.smooth i)).continuousOn.sqrt
  have hWc (l : Fin (k + 1)) :
      ContinuousOn (Function.uncurry (splitHessianSummandGen X y l)) (Jδ ×ˢ univ) := by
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
  have hRc : ContinuousOn (fun z : ℝ × X.data.M => metricScalarAt (g z.1) z.2) (Jδ ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hmetricJ).continuousOn
  let SC : ℝ → X.data.M → ℝ := fun v z => |metricScalarAt (g v) z| *
    splitPrefixRegularizedJacobianGen X y (Fin.last k) β v z
  let S0 : ℝ → X.data.M → ℝ := fun v z => |metricScalarAt (g v) z| *
    splitPrefixJacobianGen X y (Fin.last k) v z
  have hSCc : ContinuousOn (Function.uncurry SC) (Jδ ×ˢ univ) :=
    (hRc.abs.mul (hUc (Fin.last k))).congr fun _ _ => rfl
  have hS0c : ContinuousOn (Function.uncurry S0) (Jδ ×ˢ univ) :=
    (hRc.abs.mul (hωc (Fin.last k))).congr fun _ _ => rfl
  -- integrability
  have htime' : Icc s d ⊆ Icc X.kernelStart t := Icc_subset_Icc has hdt.le
  have haT : X.kernelStart < t := has.trans_lt (hsd.trans hdt)
  have hi (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ))
      (v : ℝ) (hv : v ∈ Icc s d) : Integrable (F v) (ν v) := by
    let : IsProbabilityMeasure (ν v) := hK.isProbabilityMeasure_conjugate
      (htime' hv).1 (htime' hv).2 ht0 q
    exact (continuousOn_univ.mp (hF.uncurry_left v (hsub hv))).integrable_of_hasCompactSupport
      (μ := ν v) (HasCompactSupport.of_compactSpace _)
  have hit (F : ℝ → X.data.M → ℝ) (hF : ContinuousOn (Function.uncurry F) (Jδ ×ˢ univ)) :
      IntervalIntegrable (fun v => ∫ z, F v z ∂ν v) volume s d :=
    (hK.continuousOn_conjugate_moving_integral hg haT ht0 q htime' F
      (hF.mono (prod_mono hsub Subset.rfl))).intervalIntegrable_of_Icc
        (μ := volume) hsd.le
  -- the density on the window
  have hdens : ∀ v ∈ Icc s d, ∀ z : X.data.M, splitStoppingChargeDensityGen X y β v z =
      SC v z + ∑ l : Fin (k + 1), (8 * splitHessianSummandGen X y l v z -
        splitPrefixHeatResidualGen X y δ l β v z) := by
    intro v hv z
    have hn1 : Icc (-4 : ℝ) (-1 / 2) ∈ 𝓝 v :=
      Icc_mem_nhds (by linarith only [hv.1, hs4]) (by linarith only [hv.2, hd1])
    have hn2 : Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ∈ 𝓝 v := by
      refine Icc_mem_nhds ?_ ?_
      · simp only [splittingStart, one_pow, mul_one, zero_sub]
        linarith only [hv.1, hs4, hinv]
      · simp only [splittingEnd, one_pow, mul_one, zero_sub]
        linarith only [hv.2, hd1, hδ.2]
    simp only [splitStoppingChargeDensityGen, SC, splitPrefixHeatResidualGen,
      derivWithin_of_mem_nhds hn1, derivWithin_of_mem_nhds hn2]
    rfl
  have hsplitv : ∀ v ∈ Icc s d, (∫ z, splitStoppingChargeDensityGen X y β v z ∂ν v) =
      (∫ z, SC v z ∂ν v) + ∑ l : Fin (k + 1), (8 * (∫ z, splitHessianSummandGen X y l v z ∂ν v) -
        ∫ z, splitPrefixHeatResidualGen X y δ l β v z ∂ν v) := by
    intro v hv
    have hW := fun l => hi _ (hWc l) v hv
    have hR := fun l => hi _ (hResc l) v hv
    have hT (l : Fin (k + 1)) : Integrable (fun z => 8 * splitHessianSummandGen X y l v z -
        splitPrefixHeatResidualGen X y δ l β v z) (ν v) := ((hW l).const_mul 8).sub (hR l)
    rw [integral_congr_ae (Filter.Eventually.of_forall (hdens v hv)),
      integral_add (hi SC hSCc v hv) (integrable_finsetSum _ fun l _ => hT l),
      integral_finsetSum _ fun l _ => hT l]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← integral_const_mul, ← integral_sub ((hW l).const_mul 8) (hR l)]
  have hIt (l : Fin (k + 1)) : IntervalIntegrable (fun v =>
      8 * (∫ z, splitHessianSummandGen X y l v z ∂ν v) -
        ∫ z, splitPrefixHeatResidualGen X y δ l β v z ∂ν v) volume s d :=
    ((hit _ (hWc l)).const_mul 8).sub (hit _ (hResc l))
  have hsumI : IntervalIntegrable (fun v => ∑ l : Fin (k + 1),
      (8 * (∫ z, splitHessianSummandGen X y l v z ∂ν v) -
        ∫ z, splitPrefixHeatResidualGen X y δ l β v z ∂ν v)) volume s d := by
    convert IntervalIntegrable.sum Finset.univ fun l (_ : l ∈ Finset.univ) => hIt l using 1
    funext v
    simp only [Finset.sum_apply]
  have hI : (∫ v in s..d, ∫ z, splitStoppingChargeDensityGen X y β v z ∂ν v) =
      (∫ v in s..d, ∫ z, SC v z ∂ν v) + ∑ l : Fin (k + 1),
        (8 * (∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v) -
          ((∫ z, splitPrefixRegularizedJacobianGen X y l β d z ∂ν d) -
            ∫ z, splitPrefixRegularizedJacobianGen X y l β s z ∂ν s)) := by
    have h1 : (∫ v in s..d, ∫ z, splitStoppingChargeDensityGen X y β v z ∂ν v) =
        ∫ v in s..d, ((∫ z, SC v z ∂ν v) + ∑ l : Fin (k + 1),
          (8 * (∫ z, splitHessianSummandGen X y l v z ∂ν v) -
            ∫ z, splitPrefixHeatResidualGen X y δ l β v z ∂ν v)) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hsd.le] at hv
      exact hsplitv v hv
    rw [h1, intervalIntegral.integral_add (hit SC hSCc) hsumI,
      intervalIntegral.integral_finsetSum fun l _ => hIt l]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_sub ((hit _ (hWc l)).const_mul 8) (hit _ (hResc l)),
      intervalIntegral.integral_const_mul]
    congr 1
    exact (splitPrefixRegularized_window_gen X htime hδ ha hJ y hy ht q hs4.le hsd hdt l hβ).1
  -- the cost
  have hsplitW : (∫ v in s..d, ∫ z, splitHessianWeightGen X y v z ∂ν v) =
      ∑ l : Fin (k + 1), ∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v := by
    have h1 : (∫ v in s..d, ∫ z, splitHessianWeightGen X y v z ∂ν v) =
        ∫ v in s..d, ∑ l : Fin (k + 1), ∫ z, splitHessianSummandGen X y l v z ∂ν v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le hsd.le] at hv
      simp only [splitHessianWeightGen_eq_sum]
      exact integral_finsetSum _ fun l _ => hi _ (hWc l) v hv
    rw [h1, intervalIntegral.integral_finsetSum fun l _ => hit _ (hWc l)]
  have hcost : splitStoppingCostGen X y t q s d =
      (∫ v in s..d, ∫ z, S0 v z ∂ν v) +
      4 * (∑ l : Fin (k + 1), ∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v) +
      ∑ l : Fin (k + 1), ((∫ z, splitPrefixJacobianGen X y l s z ∂ν s) -
        ∫ z, splitPrefixJacobianGen X y l d z ∂ν d) := by
    rw [← hsplitW]
    rfl
  -- the comparisons
  have herr (l : Fin (k + 1)) (v : ℝ) (z : X.data.M) :
      splitPrefixRegularizedJacobianGen X y l β v z - splitPrefixJacobianGen X y l v z ∈
        Icc (0 : ℝ) β := by
    rw [splitPrefixJacobianGen_eq_regularized_zero]
    exact regularizedPrefixJacobianGen_sub_mem_Icc g (splitPrefixCoordinatesGen y l) hβ.le v z
  have hscalar : (∫ v in s..d, ∫ z, S0 v z ∂ν v) ≤ ∫ v in s..d, ∫ z, SC v z ∂ν v := by
    apply intervalIntegral.integral_mono_on hsd.le (hit S0 hS0c) (hit SC hSCc)
    intro v hv
    apply integral_mono (hi S0 hS0c v hv) (hi SC hSCc v hv)
    intro z
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (herr (Fin.last k) v z).1) (abs_nonneg _)
  have hW0 (l : Fin (k + 1)) :
      0 ≤ ∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v :=
    intervalIntegral.integral_nonneg hsd.le fun v _ => integral_nonneg fun z => by
      rw [splitHessianSummandGen_eq_prefixHessianWeightGen]
      exact prefixHessianWeightGen_nonneg _ _ _
  have hsm : s ∈ Icc s d := left_mem_Icc.mpr hsd.le
  have hdm : d ∈ Icc s d := right_mem_Icc.mpr hsd.le
  have hends (l : Fin (k + 1)) : (∫ z, splitPrefixJacobianGen X y l s z ∂ν s) ≤
      ∫ z, splitPrefixRegularizedJacobianGen X y l β s z ∂ν s :=
    integral_mono (hi _ (hωc l) s hsm) (hi _ (hUc l) s hsm)
      fun z => sub_nonneg.mp (herr l s z).1
  have hendd (l : Fin (k + 1)) : (∫ z, splitPrefixRegularizedJacobianGen X y l β d z ∂ν d) ≤
      (∫ z, splitPrefixJacobianGen X y l d z ∂ν d) + β := by
    let : IsProbabilityMeasure (ν d) := hK.isProbabilityMeasure_conjugate
      (htime' hdm).1 (htime' hdm).2 ht0 q
    have hh := integral_mono (hi _ (hUc l) d hdm)
      ((hi _ (hωc l) d hdm).add (integrable_const (μ := ν d) β))
      (fun z => by
        change splitPrefixRegularizedJacobianGen X y l β d z ≤
          splitPrefixJacobianGen X y l d z + β
        linarith only [(herr l d z).2])
    have hadd := integral_add (hi _ (hωc l) d hdm) (integrable_const (μ := ν d) β)
    change (∫ z, splitPrefixJacobianGen X y l d z + β ∂ν d) =
      (∫ z, splitPrefixJacobianGen X y l d z ∂ν d) + (∫ _, β ∂ν d) at hadd
    change (∫ z, splitPrefixRegularizedJacobianGen X y l β d z ∂ν d) ≤
      ∫ z, splitPrefixJacobianGen X y l d z + β ∂ν d at hh
    rw [hadd] at hh
    simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] using hh
  -- assembly
  change splitStoppingCostGen X y t q s d ≤
    (∫ v in s..d, ∫ z, splitStoppingChargeDensityGen X y β v z ∂ν v) + ((k : ℝ) + 1) * β
  rw [hcost, hI]
  have hterm : ∑ l : Fin (k + 1),
      (4 * (∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v) +
        ((∫ z, splitPrefixJacobianGen X y l s z ∂ν s) -
          ∫ z, splitPrefixJacobianGen X y l d z ∂ν d)) ≤
      ∑ l : Fin (k + 1),
        ((8 * (∫ v in s..d, ∫ z, splitHessianSummandGen X y l v z ∂ν v) -
          ((∫ z, splitPrefixRegularizedJacobianGen X y l β d z ∂ν d) -
            ∫ z, splitPrefixRegularizedJacobianGen X y l β s z ∂ν s)) + β) :=
    Finset.sum_le_sum fun l _ => by linarith only [hW0 l, hends l, hendd l]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hterm
  push_cast at hterm
  linarith only [hterm, hscalar]

/-- **The charged radius at the stop over the domination and box children.** -/
theorem splitChargedRadiusAtStopGen_of_domination_box {n : ℕ}
    (hdom : SplitChargedRadiusDominationStatementGen.{u} E n)
    (hbox : SplitChargedRadiusBoxStatementGen.{u} E n) :
    SplitChargedRadiusAtStopStatementGen.{u} E n :=
  splitChargedRadiusAtStopGen_of_children splitChargedRadiusCostChargeGen_holds hdom hbox

end RicciFlow.Bamler.Structure
