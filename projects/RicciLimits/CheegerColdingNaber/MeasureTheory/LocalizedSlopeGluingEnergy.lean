/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzGluing
import CheegerColdingNaber.Topology.MetricSpace.PointwiseLipschitzLocality
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import CheegerColdingNaber.MeasureTheory.PointwiseLipschitzEnergy
import CheegerColdingNaber.Topology.MetricSpace.LipschitzProduct
import CheegerColdingNaber.Analysis.Integration.WeightedIntegralGluing

/-! Integral energy estimates for actual Lipschitz cutoff mixtures. -/
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal
namespace Metric
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A unit-Lipschitz reference costs only the mass outside the cutoff core;
the recovery mismatch has its explicit L2 cost. -/
theorem integral_pointwiseLipschitz_cutoff_mix_le_localized
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F G χ : X → ℝ} {A D : ℝ≥0}
    (hF : LipschitzWith A F) (hG : LipschitzWith 1 G) (hχ : LipschitzWith D χ)
    (hχ01 : ∀ x, χ x ∈ Icc 0 1) {K : Set X} (hK : MeasurableSet K)
    (hχK : ∀ x ∈ K, χ x = 1)
    {J : Set X} (hJ : MeasurableSet J) (hχJ : ∀ x ∈ J, ∀ᶠ y in 𝓝 x, χ y = 1)
    {ε : ℝ} (hε : 0 < ε) :
    (∫ x, (pointwiseLipschitz (fun y => G y + χ y * (F y - G y)) x).toReal ^ 2 ∂μ) ≤
      (1 + ε) * ((∫ x, (pointwiseLipschitz F x).toReal ^ 2 ∂μ) + μ.real Kᶜ) +
        ((1 + ε⁻¹) * (D : ℝ) ^ 2) * (∫ x in Jᶜ, (F x - G x) ^ 2 ∂μ) := by
  obtain ⟨C, hmix⟩ := exists_lipschitz_cutoff_mix hF hG hχ hχ01
  let a := fun x => (pointwiseLipschitz F x).toReal ^ 2
  let b := fun x => (pointwiseLipschitz G x).toReal ^ 2
  have ha : Integrable a μ :=
    (hF.pointwiseLipschitz_perturbed_energy μ zero_lt_one).2.2.2.1
  have hb : Integrable b μ :=
    (hG.pointwiseLipschitz_perturbed_energy μ zero_lt_one).2.2.2.1
  have hχm := hχ.continuous.measurable.aestronglyMeasurable (μ := μ)
  have hai : Integrable (fun x => χ x * a x) μ := by
    apply ha.mono_nonneg (hχm.mul ha.aestronglyMeasurable)
    · exact Eventually.of_forall fun x => mul_nonneg (hχ01 x).1 (sq_nonneg _)
    · exact Eventually.of_forall fun x => mul_le_of_le_one_left (sq_nonneg _) (hχ01 x).2
  have hbi : Integrable (fun x => (1 - χ x) * b x) μ := by
    apply hb.mono_nonneg ((aestronglyMeasurable_const.sub hχm).mul hb.aestronglyMeasurable)
    · exact Eventually.of_forall fun x =>
        mul_nonneg (sub_nonneg.mpr (hχ01 x).2) (sq_nonneg _)
    · exact Eventually.of_forall fun x =>
        mul_le_of_le_one_left (sq_nonneg _) (by change 1 - χ x ≤ 1; linarith [(hχ01 x).1])
  have herror : Integrable (fun x => (F x - G x) ^ 2) μ :=
    (BoundedContinuousFunction.mkOfCompact
      ⟨_, (hF.continuous.sub hG.continuous).pow 2⟩).integrable μ
  have herrori := herror.indicator hJ.compl
  have hmixi := (hmix.pointwiseLipschitz_perturbed_energy μ zero_lt_one).2.2.2.1
  have hb1 (x : X) : b x ≤ 1 := by
    have hh := hG.pointwiseLipschitz_toReal_le x
    have hz : 0 ≤ (pointwiseLipschitz G x).toReal := ENNReal.toReal_nonneg
    dsimp [b]
    norm_num only [NNReal.coe_one] at hh
    nlinarith
  have hw := integral_convex_energy_le_outside_mass hK ha hb hχm
    (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall fun x => sq_nonneg _)
    (Eventually.of_forall hχ01) (Eventually.of_forall hχK) (by norm_num : (0 : ℝ) ≤ 1)
    (Eventually.of_forall hb1)
  have hsum : Integrable (fun x => χ x * a x + (1 - χ x) * b x) μ := hai.add hbi
  have hsumi : Integrable (fun x => (1 + ε) * (χ x * a x + (1 - χ x) * b x)) μ :=
    hsum.const_mul _
  have herri : Integrable (fun x => ((1 + ε⁻¹) * (D : ℝ) ^ 2) *
      Jᶜ.indicator (fun y => (F y - G y) ^ 2) x) μ := herrori.const_mul _
  have he := integral_mono hmixi (hsumi.add herri) (fun x => ?_)
  · simp only [Pi.add_apply] at he
    rw [integral_add hsumi herri, integral_const_mul, integral_const_mul,
      integral_add hai hbi, integral_indicator hJ.compl] at he
    simp only [one_mul] at hw
    exact he.trans (add_le_add
      (mul_le_mul_of_nonneg_left hw (by positivity)) le_rfl)
  · by_cases hx : x ∈ J
    · have heq : (fun y => G y + χ y * (F y - G y)) =ᶠ[𝓝 x] F := by
        filter_upwards [hχJ x hx] with y hy
        simp only [hy, one_mul, add_sub_cancel]
      have hχx := (hχJ x hx).self_of_nhds
      rw [pointwiseLipschitz_congr_nhds heq]
      simp only [Pi.add_apply, hχx, one_mul, sub_self, zero_mul, add_zero,
        indicator_of_notMem (show x ∉ Jᶜ from fun h => h hx)]
      dsimp only [a]
      nlinarith [sq_nonneg (pointwiseLipschitz F x).toReal]
    · simp only [Pi.add_apply, indicator_of_mem (show x ∈ Jᶜ from hx)]
      convert pointwiseLipschitz_cutoff_mix_sq_le hF hG hχ x (hχ01 x) hε using 1
      dsimp only [a, b, Pi.add_apply]
      ring
end Metric
