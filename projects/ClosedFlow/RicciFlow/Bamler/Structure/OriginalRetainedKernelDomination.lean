/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSublevelTransport
import RicciFlow.Bamler.Structure.OriginalMacroAdjointEnergy
import RicciFlow.Bamler.Structure.WeightedKernelComparisonScaled
import RicciFlow.Bamler.Entropy.NashLowerTransport

/-! # Actual original-row weighted domination at retained poles

The uniform positive age gap is fixed before the source and poles. The
original unit entropy/staticity and potential cutoff produce BOTH the
reference transport and entropy inputs to the native kernel comparison.
There is no density comparison or local entropy premise.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- Numerical domination constant preceding all original closed sources
and retained points. The exponent is any strictly intermediate weight. -/
def retainedKernelComparisonConstant (A F α d : ℝ) : ℝ :=
  weightedKernelComparisonConstant 4 α 0 (-1) (A + 2 * Real.log 6)
    (Real.toNNReal ((potentialSublevelCenterDistance A F + Real.sqrt (2 * Hn 4)) /
      Real.sqrt d)) (Real.toNNReal (2 / d)) 0

/-- The fixed numerical comparison constant is positive. -/
theorem retainedKernelComparisonConstant_pos (A F α d : ℝ) :
    0 < retainedKernelComparisonConstant A F α d :=
  weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The actual original tests uniformly dominate the retained-pole
conjugate measure by the weighted original macro measure at every
admitted old time in the fixed gap window. -/
theorem ClosedUnitRicciSource.conjugate_measure_le_weighted_macro_at_retained_pole
    (hdim : Module.finrank ℝ E = 4) (A F : ℝ) {α d : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hd : 0 < d)
    (X : ClosedUnitRicciSource.{u} E) (htime : X.time = 0)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 512))
    (ha : X.kernelStart ≤ splittingStart X.time δ 1)
    (hJ : Icc X.kernelStart X.time ⊆ X.domain.regular)
    (hN : -A ≤ X.entropy) (hstatic : X.almostStatic δ)
    {t s : ℝ} (ht : t ∈ Icc (-2 : ℝ) (-1))
    (hgap : t - s ∈ Icc d (1 / 10 : ℝ)) (q : X.data.M)
    (hq : Real.exp (-F / 4) / 2 ≤
      Real.exp (-kernelPotential X.data.S.base.metric X.kernel t 0 X.data.basepoint q / 4)) :
    conjugateKernelMeasure X.data.S.base.metric X.kernel t q s ≤
      ENNReal.ofReal (retainedKernelComparisonConstant A F α d) •
        (conjugateKernelMeasure X.data.S.base.metric X.kernel 0 X.data.basepoint s).withDensity
          (fun x => ENNReal.ofReal (Real.exp (α *
            kernelPotential X.data.S.base.metric X.kernel s 0 X.data.basepoint x))) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let S := X.data.S
  let g := S.base.metric
  let K := X.kernel
  let p := X.data.basepoint
  let a := X.kernelStart
  let Y := A + 2 * Real.log 6
  let B := potentialSublevelCenterDistance A F + Real.sqrt (2 * Hn 4)
  let D : ℝ≥0 := Real.toNNReal (B / Real.sqrt d)
  let L0 : ℝ≥0 := Real.toNNReal (2 / d)
  have hK : IsEvolvingHeatKernel g a 0 K := by
    simpa only [g, S, K, a, htime] using X.isKernel
  have hJ' : Icc a 0 ⊆ X.domain.regular := by simpa only [a, htime] using hJ
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ'
  have hflow : Ioo a 0 ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ'
  have hcarrier : Icc a 0 ⊆ X.domain.carrier := hJ'.trans X.domain.regular_subset
  have hinv : 3 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ.1]
    linarith only [hδ.2]
  have haδ : a ≤ -δ⁻¹ := by
    simpa only [a, splittingStart, htime, one_pow, mul_one, zero_sub] using ha
  have ha3 : a ≤ -3 := haδ.trans (neg_le_neg hinv)
  have hs3 : -3 ≤ s := by linarith only [ht.1, hgap.2]
  have hst : s < t := by linarith only [hgap.1, hd]
  have hs0 : s < 0 := by linarith only [hst, ht.2]
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have has : a ≤ s := ha3.trans hs3
  have hat : a ≤ t := has.trans hst.le
  have hδ8 : δ ∈ Ioc (0 : ℝ) (1 / 8) := ⟨hδ.1, by linarith only [hδ.2]⟩
  have hN3 : -Y ≤ pointedNashEntropy g K (-3) 0 p := by
    have hh := X.entropy_lower_at_unit_past_age hdim A htime hδ8 ha hJ hN hstatic
      (show (3 : ℝ) ∈ Icc (1 : ℝ) δ⁻¹ from ⟨by norm_num, hinv⟩)
    simpa only [Y, show (3 : ℝ) * (3 + 1) / 2 = 6 by norm_num] using hh
  have hNs : -Y ≤ pointedNashEntropy g K s 0 p :=
    pointedNashEntropy_ge_of_reference_le S X.data.isSolution hK hg le_rfl hflow
      hcarrier (by omega : 0 < Module.finrank ℝ E) ha3 hs3 hs0 p hN3
  have hsδ : s ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub]
    constructor <;> linarith only [hinv, hs3, ht.2, hst, hδ.2]
  have hR (x : X.data.M) : -δ ≤ metricScalarAt (g s) x := by
    have hh := hstatic.scalar_lower s (by simpa only [htime] using hsδ) x
    simpa only [one_pow, inv_one, mul_one] using hh
  have hδgap : δ * (t - s) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hgap.2 hδ.1.le
    nlinarith only [hh, hδ.2]
  have hRnorm (x : X.data.M) : -1 / (t - s) ≤ metricScalarAt (g s) x := by
    have hcap : δ ≤ 1 / (t - s) := (le_div_iff₀ (sub_pos.mpr hst)).2 hδgap
    have hneg : -1 / (t - s) ≤ -δ := by simpa only [neg_div] using neg_le_neg hcap
    exact hneg.trans (hR x)
  have hB : 0 ≤ B := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hD : (D : ℝ) = B / Real.sqrt d :=
    Real.coe_toNNReal _ (div_nonneg hB (Real.sqrt_nonneg d))
  have hL0 : (L0 : ℝ) = 2 / d := Real.coe_toNNReal _ (div_nonneg (by norm_num) hd.le)
  let μ := conjugateKernelProbability g K hK hat ht0 le_rfl p
  let ν := conjugateKernelProbability g K hK hat le_rfl ht0 q
  have hself : ν = (Measure.dirac q).toProbabilityMeasure := by
    apply Subtype.ext
    exact conjugateKernelMeasure_self g K t q
  have hm := X.integral_distance_le_at_potential_sublevel hdim A F htime hδ8
    ha hJ hN hstatic ht q hq
  have hW : (riemannianWassersteinOne (g t) μ ν).toReal ≤ D * Real.sqrt (t - s) := by
    rw [hself, riemannianWassersteinOne_comm,
      riemannianWassersteinOne_dirac_toReal_eq_integral]
    apply hm.trans
    rw [hD]
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgap.1)
      (div_nonneg hB (Real.sqrt_nonneg d))
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hd))] at hh
    exact hh
  have hwait : 0 - t ≤ L0 * (t - s) := by
    rw [hL0, div_mul_eq_mul_div, le_div_iff₀ hd]
    have h1 := mul_le_mul_of_nonneg_right (show 0 - t ≤ 2 by linarith only [ht.1]) hd.le
    have h2 := mul_le_mul_of_nonneg_left hgap.1 (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h1, h2]
  have hcomp := weighted_kernel_measure_comparison_bound hα.1 hα.2 (-1) Y D L0 0
    (by simp) S X.data.isSolution hK hg hflow hcarrier has hst ht0 le_rfl le_rfl ht0
    p q hRnorm hwait (by simp) hW (Or.inl hNs)
  simp only [SolutionOn.family_metric, hdim, zero_mul, Real.exp_zero,
    ENNReal.ofReal_one, withDensity_const, one_smul] at hcomp
  convert! (postTransparency := .all) hcomp using 1
end RicciFlow.Bamler.Structure
