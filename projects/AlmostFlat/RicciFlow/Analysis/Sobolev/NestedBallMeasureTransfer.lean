/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NestedBallEnergy
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Transferring the nested-ball Sobolev estimate through a map

The lower bound uses the inner ball and the upper bound the outer ball.
The source inequality and its cutoff are proved, while the map is allowed
to have many sheets. The target measure may in particular be normalized volume.
-/

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal
namespace DifferentialGeometry.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Actual nested-ball Sobolev transfer. The power and derivative are those
of the same pulled-back function; no source Sobolev bound is assumed. -/
theorem integral_norm_rpow_le_of_nested_ball_pushforward
    {M : Type*} [MeasurableSpace M] (μ : Measure M)
    {F : E → M} (hF : Measurable F) {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p)
    {A B L : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hlower : ENNReal.ofReal A • μ ≤
      Measure.map F (volume.restrict (Metric.ball (0 : E) (ρ / 2))))
    (hupper : Measure.map F (volume.restrict (Metric.ball (0 : E) ρ)) ≤
      ENNReal.ofReal B • μ)
    {f : M → ℝ} (hf₂ : Integrable (fun y => ‖f y‖ ^ 2) μ)
    (hfp : Integrable (fun y => ‖f y‖ ^ (2 * (p : ℝ))) μ)
    (hu : ContDiff ℝ 1 (f ∘ F)) {q : M → ℝ}
    (hq : Integrable q μ) (hqnonneg : ∀ y, 0 ≤ q y)
    (hderiv : ∀ x ∈ Metric.ball (0 : E) ρ,
      ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ≤ L * q (F x)) :
    (∫ y, ‖f y‖ ^ (2 * (p : ℝ)) ∂μ) ^ ((p : ℝ)⁻¹) ≤
      ((eLpNormLESNormFDerivOneConst (volume : Measure E) p : ℝ) * B /
        A ^ ((p : ℝ)⁻¹)) *
      ((1 + 2 * (Real.radialSmoothCutoffDerivativeConstant / ρ) ^ 2) *
        (∫ y, ‖f y‖ ^ 2 ∂μ) + 2 * L * ∫ y, q y ∂μ) := by
  let ν₀ := volume.restrict (Metric.ball (0 : E) (ρ / 2))
  let ν₁ := volume.restrict (Metric.ball (0 : E) ρ)
  let C := (eLpNormLESNormFDerivOneConst (volume : Measure E) p : ℝ)
  let K := 1 + 2 * (Real.radialSmoothCutoffDerivativeConstant / ρ) ^ 2
  have hC : 0 ≤ C := NNReal.coe_nonneg _
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have h01 : ν₀ ≤ ν₁ := Measure.restrict_mono
    (Metric.ball_subset_ball (by linarith : ρ / 2 ≤ ρ)) le_rfl
  have hupper₀ : Measure.map F ν₀ ≤ ENNReal.ofReal B • μ :=
    (Measure.map_mono h01 hF).trans hupper
  have hip : Integrable (fun y => ‖f y‖ ^ (2 * (p : ℝ))) (Measure.map F ν₀) :=
    (hfp.smul_measure ENNReal.ofReal_ne_top).mono_measure hupper₀
  have hlow := integral_mono_measure hlower
    (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg (f y)) _) hip
  rw [integral_smul_measure, ENNReal.toReal_ofReal hA.le, smul_eq_mul,
    integral_map hF.aemeasurable hip.aestronglyMeasurable] at hlow
  have high (a : M → ℝ) (ha : Integrable a μ) (hn : ∀ y, 0 ≤ a y) :
      (∫ x, a (F x) ∂ν₁) ≤ B * ∫ y, a y ∂μ := by
    have hiB := ha.smul_measure (c := ENNReal.ofReal B) ENNReal.ofReal_ne_top
    have himap := hiB.mono_measure hupper
    have hh := integral_mono_measure hupper (Filter.Eventually.of_forall hn) hiB
    rwa [integral_map hF.aemeasurable himap.aestronglyMeasurable,
      integral_smul_measure, ENNReal.toReal_ofReal hB, smul_eq_mul] at hh
  have hqmap : Integrable q (Measure.map F ν₁) :=
    (hq.smul_measure ENNReal.ofReal_ne_top).mono_measure hupper
  have hqpull : Integrable (fun x => q (F x)) ν₁ :=
    (integrable_map_measure hqmap.aestronglyMeasurable hF.aemeasurable).mp hqmap
  have hgrad : Integrable (fun x => ‖fderiv ℝ (f ∘ F) x‖ ^ 2) ν₁ :=
    ((hu.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall _ _) measurableSet_ball Metric.ball_subset_closedBall
        measure_ball_lt_top.ne
  have hgradle : (∫ x, ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ∂ν₁) ≤ L * ∫ x, q (F x) ∂ν₁ := by
    rw [← integral_const_mul]
    apply integral_mono_ae hgrad (hqpull.const_mul L)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hderiv x hx
  have hsob := integral_norm_rpow_halfBall_le_energy volume hu hρ hp
  have htotal : A ^ ((p : ℝ)⁻¹) *
      (∫ y, ‖f y‖ ^ (2 * (p : ℝ)) ∂μ) ^ ((p : ℝ)⁻¹) ≤
      C * B * (K * (∫ y, ‖f y‖ ^ 2 ∂μ) + 2 * L * ∫ y, q y ∂μ) := by
    calc
      _ = (A * ∫ y, ‖f y‖ ^ (2 * (p : ℝ)) ∂μ) ^ ((p : ℝ)⁻¹) :=
        (Real.mul_rpow hA.le (integral_nonneg fun y =>
          Real.rpow_nonneg (norm_nonneg (f y)) _)).symm
      _ ≤ (∫ x, ‖f (F x)‖ ^ (2 * (p : ℝ)) ∂ν₀) ^ ((p : ℝ)⁻¹) :=
        Real.rpow_le_rpow (mul_nonneg hA.le (integral_nonneg fun y =>
          Real.rpow_nonneg (norm_nonneg (f y)) _)) hlow
            (inv_nonneg.mpr hp.coe.symm.nonneg)
      _ ≤ C * (K * (∫ x, ‖f (F x)‖ ^ 2 ∂ν₁) +
          2 * ∫ x, ‖fderiv ℝ (f ∘ F) x‖ ^ 2 ∂ν₁) := hsob
      _ ≤ C * (K * (B * ∫ y, ‖f y‖ ^ 2 ∂μ) +
          2 * (L * (B * ∫ y, q y ∂μ))) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (high _ hf₂ (fun y => sq_nonneg _)) hK
        · exact mul_le_mul_of_nonneg_left (hgradle.trans
            (mul_le_mul_of_nonneg_left (high q hq hqnonneg) hL)) (by norm_num)
      _ = _ := by ring
  calc
    _ ≤ (C * B * (K * (∫ y, ‖f y‖ ^ 2 ∂μ) + 2 * L * ∫ y, q y ∂μ)) /
        A ^ ((p : ℝ)⁻¹) := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hA ((p : ℝ)⁻¹))).mpr
      rwa [mul_comm] at htotal
    _ = _ := by dsimp only [C, K]; ring

end DifferentialGeometry.Analysis.Sobolev
