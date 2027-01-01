/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenStoppingTest
import RicciFlow.Bamler.Structure.StrongSplittingExponentialHessianSum

/-! # The weighted Hessian majorants of an original row

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_R_omega_n2_omega`
(line 6575). For `k` strong splitting coordinates on an original row and every prefix length
`l`, the cut-off, `e^{αf}`-weighted integral of the Hessian majorant
`W_l = (Σ_{i<l} |∇² y_i|²)(Σ_{i<l} |∇ y_i|^{l-2})` (`splitHessianSummandGen`, `0` for `l < 2`)
over `[-4, -1/2]` is at most `chargeMassHessianBoundGen n N k δ`, which tends to zero with `δ`
(`ClosedUnitRicciSource.splitHessianSummand_weighted_le_chargeMass`).

This is the weighted Hessian bound `∫∫ |∇y|^{l-2} |∇²y|² e^{αf} ≤ Ψ(δ)`. It is the real-power
exponential Hessian estimate `combined_rpow_exp_hessian_sum_energy_le` on the band of
`ε = 1/4`, `[-4, -1/4]`, with gradient power `p = l - 2 ≤ N + 1` and coordinate power `q = 0`;
the coordinate factor `Σ_j |y_j|⁰ = k ≥ 1` only enlarges the integrand.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Metric.Family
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

/-- The weighted Hessian budget for `k` coordinates in dimension `d`, gradient powers up to
`N + 1`. It vanishes at `δ = 0`. -/
def chargeMassHessianBoundGen (d N k : ℕ) (δ : ℝ) : ℝ :=
  (k : ℝ) ^ 3 * (Real.sqrt (strongSplittingExponentialHessianBound d (1 / 4) N) *
    Real.sqrt (2 * δ / (1 / 4) + Real.sqrt (2 * δ / (1 / 4)) *
      Real.sqrt ((128 * (N + 1 : ℝ) * (2 * N + 3) / (1 / 4)) *
        (32 * (N + 1 : ℝ) / (1 / 4)) ^ (2 * N + 1))))

theorem chargeMassHessianBoundGen_nonneg (d N k : ℕ) (δ : ℝ) :
    0 ≤ chargeMassHessianBoundGen d N k δ := by
  unfold chargeMassHessianBoundGen
  positivity

/-- The prefix majorant is below the full product, with the cutoff and the weight. -/
private theorem prefix_product_le_full {k : ℕ} (c : ℕ) (h u : Fin k → ℝ)
    (hh : ∀ i, 0 ≤ h i) (hu : ∀ i, 0 ≤ u i) {χ w K : ℝ} (hχ : χ ∈ Icc (0 : ℝ) 1)
    (hw : 0 ≤ w) (hK : 1 ≤ K) :
    χ * ((∑ i, if i.val < c then h i else 0) * (∑ i, if i.val < c then u i else 0)) * w ≤
      (∑ i, h i) * (∑ i, u i) * K * w := by
  have hA : (∑ i, if i.val < c then h i else 0) ≤ ∑ i, h i :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> simp only [le_refl, hh i]
  have hB : (∑ i, if i.val < c then u i else 0) ≤ ∑ i, u i :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> simp only [le_refl, hu i]
  have hA0 : 0 ≤ ∑ i, if i.val < c then h i else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp only [le_refl, hh i]
  have hB0 : 0 ≤ ∑ i, if i.val < c then u i else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> simp only [le_refl, hu i]
  have hS0 : 0 ≤ ∑ i, h i := Finset.sum_nonneg fun i _ => hh i
  have hT0 : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => hu i
  have hAB : (∑ i, if i.val < c then h i else 0) * (∑ i, if i.val < c then u i else 0) ≤
      (∑ i, h i) * (∑ i, u i) := mul_le_mul hA hB hB0 hS0
  have hAB0 := mul_nonneg hA0 hB0
  have hST0 := mul_nonneg hS0 hT0
  calc χ * ((∑ i, if i.val < c then h i else 0) * (∑ i, if i.val < c then u i else 0)) * w
      ≤ 1 * ((∑ i, h i) * (∑ i, u i)) * w := by
        gcongr
        exact hχ.2
    _ ≤ (∑ i, h i) * (∑ i, u i) * K * w := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hST0 hK) hw

/-- **Weighted Hessian majorant.** On an original row with
`δ ≤ (min (1/4) (16 (N + 1))⁻¹)² / 2`, `k ≤ N + 3` and `α ≤ 1/8`, for every prefix `l`,
`∫_{-4}^{-1/2} ∫ χ W_l e^{αf} dν ≤ chargeMassHessianBoundGen n N k δ`. -/
theorem ClosedUnitRicciSource.splitHessianSummand_weighted_le_chargeMass
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0) {δ α : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hsmall : δ ≤ (min (1 / 4 : ℝ) (16 * (N + 1 : ℝ))⁻¹) ^ 2 / 2)
    (ha : X.kernelStart ≤ splittingStart 0 δ 1) (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    {k : ℕ} (hkN : k ≤ N + 3) (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (hα : α ∈ Icc (0 : ℝ) (1 / 8)) (l : Fin (k + 1)) :
    IntervalIntegrable (fun t => ∫ x, macroJacobianTimeCutoff t *
        splitHessianSummandGen X y l t x *
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t)
        volume (-4) (-1 / 2) ∧
      (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, macroJacobianTimeCutoff t *
        splitHessianSummandGen X y l t x *
        Real.exp (α * kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint t) ≤
        chargeMassHessianBoundGen (Module.finrank ℝ E) N k δ := by
  classical
  let g := X.data.S.base.metric
  let K := X.kernel
  let a := X.kernelStart
  let ν := fun t => conjugateKernelMeasure g K 0 X.data.basepoint t
  let f := fun t => kernelPotential g K t 0 X.data.basepoint
  let w := fun t x => Real.exp (α * f t x)
  let D := Icc (-4 : ℝ) (-1 / 2)
  let D' := Icc (-4 : ℝ) (-1 / 4)
  let Hs := fun t x => ∑ i : Fin k, normSq0S (g t) x 2 (hessTensorAt (g t) (y i t) x)
  let Us := fun t x => ∑ i : Fin k, Real.sqrt (normGradSqFun (g t) (y i t) x) ^ (l.val - 2)
  let G := fun t x => Hs t x * Us t x * (k : ℝ) * w t x
  let L := fun t x => macroJacobianTimeCutoff t * splitHessianSummandGen X y l t x * w t x
  have hK : IsEvolvingHeatKernel g a 0 K := by simpa only [htime] using X.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hmin : min (1 / 4 : ℝ) (16 * (N + 1 : ℝ))⁻¹ ≤ 1 / 4 := min_le_left _ _
  have hmin0 : 0 ≤ min (1 / 4 : ℝ) (16 * (N + 1 : ℝ))⁻¹ := le_min (by norm_num) (by positivity)
  have hδ32 : δ ≤ 1 / 32 := by nlinarith only [hsmall, hmin, hmin0]
  have hinv : 32 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ]
    linarith only [hδ32]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [splittingStart, one_pow, mul_one, zero_sub] using ha
  have hD'time : D' ⊆ Icc a 0 := fun t ht =>
    ⟨by linarith only [haδ, hinv, ht.1], by linarith only [ht.2]⟩
  have hD'sub : D' ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [ht.1, ht.2, hinv, hδ32]
  have hDD' : D ⊆ D' := Icc_subset_Icc le_rfl (by norm_num)
  have hbefore : D' ⊆ Ico a 0 := fun t ht => ⟨(hD'time ht).1, by linarith only [ht.2]⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono hD'time Subset.rfl)
  have hys (i : Fin k) := (hy.smooth i).mono (prod_mono hD'sub Subset.rfl)
  have hhess (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2)) (D' ×ˢ univ) :=
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc (by norm_num))
      hmetric (X.data.isSolution.smoothMetric.metricTensor_cont.mono (hD'time.trans hcarrier))
      (y i) (hys i)
  have hgrad (i : Fin k) : ContinuousOn (fun z : ℝ × X.data.M =>
      Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2)) (D' ×ˢ univ) :=
    (contMDiffOn_gradient_energy_of_joint_metric_within_normed g hmetric
      (hys i)).continuousOn.sqrt
  have hf := (kernelPotential_contMDiffOn_earlier hK le_rfl X.data.basepoint).mono
    (prod_mono hbefore Subset.rfl)
  have hwc : ContinuousOn (Function.uncurry w) (D' ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (hf.continuousOn.const_mul α)
  have hχc : ContinuousOn (fun z : ℝ × X.data.M => macroJacobianTimeCutoff z.1) (D' ×ˢ univ) :=
    (macroJacobianTimeCutoff_contDiff.continuous.comp continuous_fst).continuousOn
  have hWc : ContinuousOn (Function.uncurry (splitHessianSummandGen X y l)) (D' ×ˢ univ) := by
    change ContinuousOn (fun z : ℝ × X.data.M => if 2 ≤ l.val then
      (∑ i : Fin k, if i.val < l.val then
        normSq0S (g z.1) z.2 2 (hessTensorAt (g z.1) (y i z.1) z.2) else 0) *
      (∑ i : Fin k, if i.val < l.val then
        Real.sqrt (normGradSqFun (g z.1) (y i z.1) z.2) ^ (l.val - 2) else 0)
      else 0) (D' ×ˢ univ)
    refine continuousOn_ite_zero _ fun _ => ContinuousOn.mul ?_ ?_
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact hhess i
    · refine continuousOn_finsetSum _ fun i _ => continuousOn_ite_zero _ fun _ => ?_
      exact (hgrad i).pow _
  have hLc : ContinuousOn (Function.uncurry L) (D' ×ˢ univ) :=
    ((hχc.mul hWc).mul hwc).congr fun _ _ => rfl
  have hGc : ContinuousOn (Function.uncurry G) (D' ×ˢ univ) := by
    have h1 : ContinuousOn (Function.uncurry Hs) (D' ×ˢ univ) :=
      (continuousOn_finsetSum Finset.univ fun i _ => hhess i).congr fun _ _ => rfl
    have h2 : ContinuousOn (Function.uncurry Us) (D' ×ˢ univ) :=
      (continuousOn_finsetSum Finset.univ fun i _ => (hgrad i).pow (l.val - 2)).congr
        fun _ _ => rfl
    exact (((h1.mul h2).mul continuousOn_const).mul hwc).congr fun _ _ => rfl
  have hmeanL := hK.continuousOn_conjugate_moving_integral hg
    (by linarith only [haδ, hinv] : a < 0) le_rfl X.data.basepoint hD'time L hLc
  have hmeanG := hK.continuousOn_conjugate_moving_integral hg
    (by linarith only [haδ, hinv] : a < 0) le_rfl X.data.basepoint hD'time G hGc
  have hiL : IntervalIntegrable (fun t => ∫ x, L t x ∂ν t) volume (-4) (-1 / 2) :=
    (hmeanL.mono hDD').intervalIntegrable_of_Icc (by norm_num)
  have hiG : IntervalIntegrable (fun t => ∫ x, G t x ∂ν t) volume (-4) (-1 / 4) :=
    hmeanG.intervalIntegrable_of_Icc (by norm_num)
  have hiG' : IntervalIntegrable (fun t => ∫ x, G t x ∂ν t) volume (-4) (-1 / 2) :=
    (hmeanG.mono hDD').intervalIntegrable_of_Icc (by norm_num)
  have hG0 (t : ℝ) (x : X.data.M) : 0 ≤ G t x := by
    have h1 : 0 ≤ Hs t x := Finset.sum_nonneg fun i _ => normSq0S_nonneg _ _ _ _
    have h2 : 0 ≤ Us t x := Finset.sum_nonneg fun i _ => by positivity
    have h3 : 0 ≤ w t x := Real.exp_nonneg _
    positivity
  have hpoint (t : ℝ) (x : X.data.M) : L t x ≤ G t x := by
    change macroJacobianTimeCutoff t * splitHessianSummandGen X y l t x * w t x ≤ G t x
    unfold splitHessianSummandGen
    split_ifs with h2
    · have hk1 : (1 : ℝ) ≤ k := by
        have := Nat.le_of_lt_succ l.isLt
        exact_mod_cast (by omega : 1 ≤ k)
      exact prefix_product_le_full l.val _ _ (fun i => normSq0S_nonneg _ _ _ _)
        (fun i => by positivity) (macroJacobianTimeCutoff_mem_Icc t) (Real.exp_nonneg _) hk1
    · rw [mul_zero, zero_mul]
      exact hG0 t x
  have hspace (t : ℝ) (ht : t ∈ D) : (∫ x, L t x ∂ν t) ≤ ∫ x, G t x ∂ν t := by
    have htD' := hDD' ht
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate
      (hD'time htD').1 (hD'time htD').2 le_rfl X.data.basepoint
    have hiL := (continuousOn_univ.mp (hLc.uncurry_left t htD')).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    have hiG := (continuousOn_univ.mp (hGc.uncurry_left t htD')).integrable_of_hasCompactSupport
      (μ := ν t) (HasCompactSupport.of_compactSpace _)
    exact integral_mono hiL hiG (hpoint t)
  have hmono := intervalIntegral.integral_mono_on (by norm_num : (-4 : ℝ) ≤ -1 / 2)
    hiL hiG' hspace
  have hbig := intervalIntegral.integral_mono_interval (le_rfl : (-4 : ℝ) ≤ -4)
    (by norm_num : (-4 : ℝ) ≤ -1 / 2) (by norm_num : (-1 / 2 : ℝ) ≤ -1 / 4)
    (Filter.Eventually.of_forall (fun t => integral_nonneg (fun x => hG0 t x))) hiG
  -- the real-power exponential Hessian estimate
  have hlN : ((l.val - 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have := Nat.le_of_lt_succ l.isLt
    exact_mod_cast (by omega : l.val - 2 ≤ N + 1)
  have hcomb := hy.combined_rpow_exp_hessian_sum_energy_le X.data.isSolution hK hg ha le_rfl
    hflow hcarrier hδ (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) one_pos N
    ((l.val - 2 : ℕ) : ℝ) 0 ⟨Nat.cast_nonneg _, hlN⟩ ⟨le_rfl, by positivity⟩ hsmall hα
  have hs : splittingStart (0 : ℝ) (1 / 4) 1 = -4 := by norm_num [splittingStart]
  have hd : splittingEnd (0 : ℝ) (1 / 4) 1 = -1 / 4 := by norm_num [splittingEnd]
  rw [hs, hd] at hcomb
  simp only [Real.rpow_natCast, Real.rpow_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcomb
  refine ⟨hiL, ?_⟩
  change (∫ t in (-4 : ℝ)..(-1 / 2), ∫ x, L t x ∂ν t) ≤ _
  exact hmono.trans (hbig.trans hcomb)

end RicciFlow.Bamler.Structure
