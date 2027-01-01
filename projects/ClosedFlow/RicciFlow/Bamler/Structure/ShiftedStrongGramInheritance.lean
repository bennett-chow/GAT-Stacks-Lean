/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarFloorKernelL2Transfer
import RicciFlow.Bamler.Structure.PotentialSublevelTransport
import RicciFlow.Bamler.Structure.StrongSplittingGramLp
import RicciFlow.Bamler.Entropy.NashLowerTransport

/-! # Actual original-row Gram inheritance at retained poles

All poles, coordinates and kernels stay on the original closed source.
The macro age can exceed two: the actual scalar floor times the fixed
age cap, rather than the false literal age bound, controls its moment.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- A numerical transfer constant chosen before every source, pole and
coordinate rank, using only the original entropy/potential budgets and
the target shifted band. -/
def shiftedStrongGramTransferConstant (A F γ : ℝ) : ℝ :=
  let M := 2 + γ⁻¹
  weightedKernelComparisonConstant 4 (1 / 4) 0 (-1)
    (A + 2 * Real.log (M * (M + 1) / 2))
    (Real.toNNReal ((potentialSublevelCenterDistance A F + Real.sqrt (2 * Hn 4)) /
      Real.sqrt γ)) (Real.toNNReal (2 / γ)) 0 * Real.sqrt (Real.exp 3)

/-- Positivity of the fixed shifted-Gram transfer constant. -/
theorem shiftedStrongGramTransferConstant_pos (A F γ : ℝ) :
    0 < shiftedStrongGramTransferConstant A F γ := by
  exact mul_pos (weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _)
    (Real.sqrt_pos.2 (Real.exp_pos _))

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Original splitting, unit entropy/staticity and the actual potential
cutoff produce a uniform Gram L1 estimate at EVERY time of the fixed
shifted band. No shifted splitting, transport or density estimate is an input. -/
theorem ClosedUnitRicciSource.shifted_gram_integral_le_original_error
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {γ : ℝ}
    (hγ : γ ∈ Ioc (0 : ℝ) (1 / 10)) (X : ClosedUnitRicciSource.{u} E)
    (htime : X.time = 0) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (hsmall : δ ≤ ((3 + γ⁻¹)⁻¹) ^ 2 / 32)
    (hbudget : δ * (2 + γ⁻¹) ≤ 1)
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {k : ℕ} (y : Fin k → ℝ → X.data.M → ℝ)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {t s : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4))
    (hs : s ∈ Icc (t - γ⁻¹) (t - γ)) (i j : Fin k) :
    (∫ x, |(X.data.S.base.metric s).inner x
      (gradientFun (X.data.S.base.metric s) (y i s) x)
      (gradientFun (X.data.S.base.metric s) (y j s) x) - (if i = j then 1 else 0)|
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel t q s) ≤
    shiftedStrongGramTransferConstant A F γ *
      Real.sqrt (Real.sqrt (9 * δ * (3 + γ⁻¹)) * (3 : ℝ) ^ (3 + γ⁻¹)) := by
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let M := 2 + γ⁻¹
  let ε := (3 + γ⁻¹)⁻¹
  let Y := A + 2 * Real.log (M * (M + 1) / 2)
  let B := potentialSublevelCenterDistance A F + Real.sqrt (2 * Hn 4)
  let D : ℝ≥0 := Real.toNNReal (B / Real.sqrt γ)
  let L0 : ℝ≥0 := Real.toNNReal (2 / γ)
  have hK : IsEvolvingHeatKernel g a 0 K := by
    simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ.1
  have hM : 1 < M := by dsimp only [M]; linarith only [hγinv]
  have hε : ε ∈ Ioo (0 : ℝ) 1 := by
    have hb : 0 < 3 + γ⁻¹ := by linarith only [hγinv]
    exact ⟨inv_pos.mpr hb, (inv_lt_one₀ hb).2 (by linarith only [hγinv])⟩
  have hMinv : M ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    dsimp only [M]
    nlinarith only [hbudget]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have haM : a ≤ -M := haδ.trans (neg_le_neg hMinv)
  have hsM : -M ≤ s := by dsimp only [M]; linarith only [hs.1, ht.1]
  have hs0 : s < 0 := by linarith only [hs.2, ht.2, hγ.1]
  have hst : s < t := by linarith only [hs.2, hγ.1]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have has : a ≤ s := haM.trans hsM
  have hat : a ≤ t := has.trans hst.le
  have hδ8 : δ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hδ.1, by linarith only [hδ.2]⟩
  have hNM := X.entropy_lower_at_unit_past_age hdim A htime hδ8 ha hJ hN hstatic
    (show M ∈ Icc (1 : ℝ) δ⁻¹ from ⟨hM.le, hMinv⟩)
  have hNs : -Y ≤ pointedNashEntropy g K s 0 p :=
    pointedNashEntropy_ge_of_reference_le S X.data.isSolution hK hg le_rfl hflow
      hcarrier (by omega : 0 < Module.finrank ℝ E) haM hsM hs0 p hNM
  have hsδ : s ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hsM, hMinv, hs.2, ht.2, hγ.1, hδ.2]
  have hR (x : X.data.M) : -δ ≤ metricScalarAt (g s) x := by
    have hh := hstatic.scalar_lower s (by simpa only [htime] using hsδ) x
    simpa only [one_pow, inv_one, mul_one] using hh
  have hδgap : δ * (t - s) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left
      (show t - s ≤ M by dsimp only [M]; linarith only [hs.1]) hδ.1.le
    exact hh.trans hbudget
  have hRnorm (x : X.data.M) : -1 / (t - s) ≤ metricScalarAt (g s) x := by
    have hd : δ ≤ 1 / (t - s) :=
      (le_div_iff₀ (sub_pos.mpr hst)).2 hδgap
    have hneg : -1 / (t - s) ≤ -δ := by
      simpa only [neg_div] using neg_le_neg hd
    exact hneg.trans (hR x)
  have hmacroBudget : (0 - s) * δ ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right (show 0 - s ≤ M by linarith only [hsM]) hδ.1.le
    have hbudgetM : δ * M ≤ 1 := hbudget
    nlinarith only [hh, hbudgetM]
  have hB : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hD : (D : ℝ) = B / Real.sqrt γ := Real.coe_toNNReal _ (div_nonneg hB (Real.sqrt_nonneg γ))
  have hL0 : (L0 : ℝ) = 2 / γ := Real.coe_toNNReal _ (div_nonneg (by norm_num) hγ.1.le)
  let μ := conjugateKernelProbability g K hK hat ht0 le_rfl p
  let ν := conjugateKernelProbability g K hK hat le_rfl ht0 q
  have hself : ν = (Measure.dirac q).toProbabilityMeasure := by
    apply Subtype.ext
    exact conjugateKernelMeasure_self g K t q
  have hmoment := X.integral_distance_le_at_potential_sublevel hdim A F htime hδ8
    ha hJ hN hstatic ht q hq
  have hW : (riemannianWassersteinOne (g t) μ ν).toReal ≤ D * Real.sqrt (t - s) := by
    rw [hself, riemannianWassersteinOne_comm,
      riemannianWassersteinOne_dirac_toReal_eq_integral]
    apply hmoment.trans
    rw [hD]
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (show γ ≤ t - s by linarith only [hs.2])) (div_nonneg hB (Real.sqrt_nonneg γ))
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hγ.1))] at hh
    exact hh
  have hwait : 0 - t ≤ L0 * (t - s) := by
    rw [hL0, div_mul_eq_mul_div, le_div_iff₀ hγ.1]
    have h1 := mul_le_mul_of_nonneg_right (show 0 - t ≤ 2 by linarith only [ht.1]) hγ.1.le
    have h2 := mul_le_mul_of_nonneg_left (show γ ≤ t - s by linarith only [hs.2])
      (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h1, h2]
  let ψ := fun x => (g s).inner x (gradientFun (g s) (y i s) x)
    (gradientFun (g s) (y j s) x) - (if i = j then 1 else 0)
  have hband : Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ⊆ Icc a 0 := by
    intro v hv
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub] at hv
    exact ⟨haδ.trans hv.1, hv.2.trans (neg_nonpos.mpr hδ.1.le)⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono hband Subset.rfl)
  let Φ := fun v x => (g v).inner x (gradientFun (g v) (y i v) x)
    (gradientFun (g v) (y j v) x) - (if i = j then 1 else 0)
  have hΦ : ContinuousOn (Function.uncurry Φ)
      (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ×ˢ univ) :=
    (gradient_pairing_continuousOn_family g hmetric (y i) (y j)
      (hy.smooth i) (hy.smooth j)).sub continuousOn_const
  have hψ : Continuous ψ := continuousOn_univ.mp (hΦ.uncurry_left s hsδ)
  have hcomp := integral_abs_le_common_reference_kernel_l2_of_scalar_floor_budget
    hdim Y D L0 0 (by simp) S X.data.isSolution hK hg hflow hcarrier has hst ht0
    le_rfl le_rfl ht0 hmacroBudget p q hRnorm hR hNs hwait (by simp) hW ψ hψ
  have hsε : s ∈ Icc (splittingStart 0 ε 1) (splittingEnd 0 ε 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub, ε, inv_inv]
    dsimp only [M] at hsM
    constructor <;> linarith only [hsM, hs.2, ht.2, hγ.1, hε.2]
  have hGram := hy.gram_rpow_integral_le_on_epsilon_band X.data.isSolution hK hg
    (by simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha)
    le_rfl (by simpa only [splittingStart, one_pow, mul_one, zero_sub] using
      (Ioo_subset_Ioo haδ le_rfl).trans hflow) (hband.trans hcarrier)
    hδ.1 hε hsmall (by norm_num : (0 : ℝ) < 1) hsε
    (show (2 : ℝ) ∈ Icc (1 : ℝ) ε⁻¹ by
      simp only [ε, inv_inv]; constructor <;> linarith only [hγinv]) i j
  have hGram' : (∫ x, ψ x ^ 2 ∂conjugateKernelMeasure g K 0 p s) ≤
      Real.sqrt (9 * δ * (3 + γ⁻¹)) * (3 : ℝ) ^ (3 + γ⁻¹) := by
    simpa only [Real.rpow_two, sq_abs, ε, inv_inv, div_inv_eq_mul] using hGram
  exact hcomp.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGram')
    (shiftedStrongGramTransferConstant_pos A F γ).le)
end RicciFlow.Bamler.Structure
