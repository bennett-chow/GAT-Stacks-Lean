/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RelaxedSlopeEnergyMeasure

/-!
# Relaxed slopes and energy under dominated measures

The canonical Mathlib L2 measure-comparison map preserves actual relaxed slopes
under domination by a finite multiple of the source measure. Cheeger energy
obeys the same comparison. Constant measure scaling gives exact energy scaling,
commutes with the canonical slope, and scales its actual energy measure.
All statements include the zero scalar; no finite original mass, properness or
quadraticity assumption is needed for this measure-transport layer.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ENNReal NNReal
namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem IsRelaxedSlope.of_measure_le_smul {μ ν : Measure X} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hμν : μ ≤ c • ν) {u G : Lp ℝ 2 ν} (hG : IsRelaxedSlope ν u G) :
    IsRelaxedSlope μ (Lp.LpToLpOfMeasureLeSMul hc hμν u)
      (Lp.LpToLpOfMeasureLeSMul hc hμν G) := by
  let T := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hc hμν
  have hcont : Continuous (fun p : Lp ℝ 2 ν × Lp ℝ 2 ν => (T p.1, T p.2)) :=
    (T.continuous.comp continuous_fst).prodMk (T.continuous.comp continuous_snd)
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hμν
  apply closure_minimal (s := boundedLipschitzSlopePairs ν)
    (t := {p | IsRelaxedSlope μ (T p.1) (T p.2)}) ?_
      ((isClosed_relaxedSlopePairs μ).preimage hcont) hG
  rintro p ⟨f, K, hK, hf, he, hF⟩
  apply subset_closure
  refine ⟨f, K, hK, hf.of_measure_le_smul hc hμν, ?_, ?_⟩
  · have hrep : (p.1 : X → ℝ) =ᵐ[ν] f := by
      rw [← he]
      exact hf.coeFn_toLp
    apply Lp.ext
    filter_upwards [(hf.of_measure_le_smul hc hμν).coeFn_toLp,
      Lp.coeFn_LpToLpOfMeasureLeSMul hc hμν p.1,
      hac.ae_eq hrep] with x hx hy hz
    exact hx.trans (hz.symm.trans hy.symm)
  · filter_upwards [hac.ae_le hF, Lp.coeFn_LpToLpOfMeasureLeSMul hc hμν p.2]
      with x hx hy
    exact hx.trans_eq hy.symm

variable [OpensMeasurableSpace X]
omit [PseudoMetricSpace X] [OpensMeasurableSpace X] in
private theorem ofReal_norm_sq_eq_lintegral (μ : Measure X) (u : Lp ℝ 2 μ) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (u x ^ 2) ∂μ := by
  have he : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  rw [he]
  exact ofReal_integral_eq_lintegral_ofReal (Lp.memLp u).integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _)

theorem cheegerEnergy_of_measure_le_smul_le {μ ν : Measure X} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (hμν : μ ≤ c • ν) (u : Lp ℝ 2 ν) :
    cheegerEnergy μ (Lp.LpToLpOfMeasureLeSMul hc hμν u) ≤ c * cheegerEnergy ν u := by
  by_cases hc0 : c = 0
  · have hμ : μ = 0 := le_antisymm (by simpa [hc0] using hμν) bot_le
    subst μ
    have hz : Lp.LpToLpOfMeasureLeSMul hc hμν u = 0 := by
      apply Lp.ext
      rw [ae_zero]
      exact Filter.eventually_bot
    rw [hz, cheegerEnergy_zero, hc0, zero_mul]
  by_cases hu : cheegerEnergy ν u = ∞
  · rw [hu, ENNReal.mul_top hc0]
    exact le_top
  let G := minimalRelaxedSlope u hu
  let T := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hc hμν
  have hrel := (minimalRelaxedSlope_spec u hu).1.of_measure_le_smul hc hμν
  have hn : ENNReal.ofReal (‖T G‖ ^ 2) ≤ c * ENNReal.ofReal (‖G‖ ^ 2) := by
    rw [ofReal_norm_sq_eq_lintegral, ofReal_norm_sq_eq_lintegral]
    have he : (fun x => ENNReal.ofReal (T G x ^ 2)) =ᵐ[μ]
        (fun x => ENNReal.ofReal (G x ^ 2)) := by
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc hμν G] with x hx
      rw [show T G x = G x from hx]
    rw [lintegral_congr_ae he]
    apply (lintegral_mono' hμν le_rfl).trans_eq
    rw [lintegral_smul_measure, smul_eq_mul]
  apply hrel.cheegerEnergy_le.trans
  rw [(minimalRelaxedSlope_spec u hu).2]
  exact (mul_le_mul' le_rfl hn).trans_eq (by ring)

theorem cheegerEnergy_smul_measure {μ : Measure X} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (u : Lp ℝ 2 μ) :
    cheegerEnergy (c • μ) (Lp.LpToLpOfMeasureLeSMul hc le_rfl u) = c * cheegerEnergy μ u := by
  let T := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hc (le_refl (c • μ))
  apply le_antisymm (cheegerEnergy_of_measure_le_smul_le hc le_rfl u)
  by_cases hc0 : c = 0
  · conv_lhs => rw [hc0, zero_mul]
    exact bot_le
  have hci : c⁻¹ ≠ ∞ := by simpa only [ENNReal.inv_ne_top] using hc0
  have hback : μ ≤ c⁻¹ • (c • μ) := by
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 hc, one_smul]
  let S := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hci hback
  have hST : S (T u) = u := by
    have hac : μ ≪ c • μ := Measure.absolutelyContinuous_smul hc0
    apply Lp.ext
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hci hback (T u),
      hac.ae_eq (Lp.coeFn_LpToLpOfMeasureLeSMul hc le_rfl u)] with x hx hy
    exact hx.trans hy
  have hb := cheegerEnergy_of_measure_le_smul_le hci hback (T u)
  change cheegerEnergy μ (S (T u)) ≤ c⁻¹ * cheegerEnergy (c • μ) (T u) at hb
  rw [hST] at hb
  calc
    c * cheegerEnergy μ u ≤ c * (c⁻¹ * cheegerEnergy (c • μ) (T u)) :=
      mul_le_mul' le_rfl hb
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]

theorem cheegerEnergy_smul_measure_ne_top {μ : Measure X} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) :
    cheegerEnergy (c • μ) (Lp.LpToLpOfMeasureLeSMul hc le_rfl u) ≠ ∞ := by
  rw [cheegerEnergy_smul_measure hc u]
  exact ENNReal.mul_ne_top hc hu

theorem minimalRelaxedSlope_smul_measure {μ : Measure X} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) :
    minimalRelaxedSlope (Lp.LpToLpOfMeasureLeSMul hc (le_refl (c • μ)) u)
      (cheegerEnergy_smul_measure_ne_top hc u hu) =
      Lp.LpToLpOfMeasureLeSMul hc le_rfl (minimalRelaxedSlope u hu) := by
  let G := minimalRelaxedSlope u hu
  let T := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) hc (le_refl (c • μ))
  apply Eq.symm
  apply (minimalRelaxedSlope_eq_iff (T u) (cheegerEnergy_smul_measure_ne_top hc u hu) (T G)).mpr
  refine ⟨(minimalRelaxedSlope_spec u hu).1.of_measure_le_smul hc le_rfl, ?_⟩
  have hn : ENNReal.ofReal (‖T G‖ ^ 2) = c * ENNReal.ofReal (‖G‖ ^ 2) := by
    rw [ofReal_norm_sq_eq_lintegral, ofReal_norm_sq_eq_lintegral]
    have he : (fun x => ENNReal.ofReal (T G x ^ 2)) =ᵐ[c • μ]
        (fun x => ENNReal.ofReal (G x ^ 2)) := by
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc le_rfl G] with x hx
      rw [show T G x = G x from hx]
    rw [lintegral_congr_ae he, lintegral_smul_measure, smul_eq_mul]
  rw [hn, show cheegerEnergy (c • μ) (T u) = c * cheegerEnergy μ u from
    cheegerEnergy_smul_measure hc u, (minimalRelaxedSlope_spec u hu).2]
  ring

theorem relaxedSlopeEnergyMeasure_smul_measure {μ : Measure X} {c : ℝ≥0∞}
    (hc : c ≠ ∞) (u : Lp ℝ 2 μ) (hu : cheegerEnergy μ u ≠ ∞) :
    relaxedSlopeEnergyMeasure (Lp.LpToLpOfMeasureLeSMul hc (le_refl (c • μ)) u)
      (cheegerEnergy_smul_measure_ne_top hc u hu) = c • relaxedSlopeEnergyMeasure u hu := by
  unfold relaxedSlopeEnergyMeasure
  rw [minimalRelaxedSlope_smul_measure hc u hu, ← withDensity_smul_measure]
  apply withDensity_congr_ae
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc (le_refl (c • μ))
    (minimalRelaxedSlope u hu)] with x hx
  rw [hx]

end MeasureTheory
