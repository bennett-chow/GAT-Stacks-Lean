/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CompactSupportEnergy
import RicciFlow.Analysis.Calculus.RadialCutoff
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A scalar Sobolev estimate on nested Euclidean balls

The actual radial cutoff has a dimension-independent derivative bound.
Applying the compact-support energy estimate to its product with a function
controls the inner-ball power integral by outer-ball scalar energy.
-/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace DifferentialGeometry.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A proved nested-ball Sobolev estimate, with the actual cutoff constant
and no injectivity or volume lower bound. -/
theorem integral_norm_rpow_halfBall_le_energy
    (μ : Measure E) [IsAddHaarMeasure μ] {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ≥0} (hp : NNReal.HolderConjugate (Module.finrank ℝ E) p) :
    (∫ x in Metric.ball (0 : E) (ρ / 2), ‖u x‖ ^ (2 * (p : ℝ)) ∂μ) ^ ((p : ℝ)⁻¹) ≤
      (eLpNormLESNormFDerivOneConst μ p : ℝ) *
        ((1 + 2 * (Real.radialSmoothCutoffDerivativeConstant / ρ) ^ 2) *
          (∫ x in Metric.ball (0 : E) ρ, ‖u x‖ ^ 2 ∂μ) +
          2 * ∫ x in Metric.ball (0 : E) ρ, ‖fderiv ℝ u x‖ ^ 2 ∂μ) := by
  let χ : E → ℝ := Real.radialSmoothCutoff ρ
  let v : E → ℝ := fun x => χ x * u x
  let K := Real.radialSmoothCutoffDerivativeConstant / ρ
  have hK : 0 ≤ K := div_nonneg Real.radialSmoothCutoffDerivativeConstant_pos.le hρ.le
  have hχ : ContDiff ℝ 1 χ := (Real.contDiff_radialSmoothCutoff ρ).of_le (by simp)
  have hv : ContDiff ℝ 1 v := hχ.mul hu
  have hcχ := Real.hasCompactSupport_radialSmoothCutoff (E := E) hρ
  have hcv : HasCompactSupport v := hcχ.1.mul_right
  have htv : tsupport v ⊆ Metric.ball (0 : E) ρ :=
    tsupport_mul_subset_left.trans hcχ.2
  have hnorm (x : E) : ‖v x‖ ≤ ‖u x‖ := by
    have h := Real.radialSmoothCutoff_mem_Icc ρ x
    change ‖χ x * u x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hdv (x : E) : ‖fderiv ℝ v x‖ ≤ K * ‖u x‖ + ‖fderiv ℝ u x‖ := by
    have h := (hχ.differentiable one_ne_zero x).hasFDerivAt.mul
      (hu.differentiable one_ne_zero x).hasFDerivAt
    change HasFDerivAt v _ x at h
    rw [h.fderiv]
    have hb := Real.norm_fderiv_radialSmoothCutoff_le (E := E) hρ x
    have hval := Real.radialSmoothCutoff_mem_Icc ρ x
    calc
      _ ≤ ‖χ x • fderiv ℝ u x‖ + ‖u x • fderiv ℝ χ x‖ := norm_add_le _ _
      _ = χ x * ‖fderiv ℝ u x‖ + ‖u x‖ * ‖fderiv ℝ χ x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hval.1]
      _ ≤ ‖fderiv ℝ u x‖ + ‖u x‖ * K :=
        add_le_add (mul_le_of_le_one_left (norm_nonneg _) hval.2)
          (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      _ = _ := by ring
  have hiu : IntegrableOn (fun x => ‖u x‖ ^ 2) (Metric.ball (0 : E) ρ) μ :=
    (hu.continuous.norm.pow 2).continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall _ _) measurableSet_ball Metric.ball_subset_closedBall
      measure_ball_lt_top.ne
  have hid : IntegrableOn (fun x => ‖fderiv ℝ u x‖ ^ 2) (Metric.ball (0 : E) ρ) μ :=
    ((hu.continuous_fderiv one_ne_zero).norm.pow 2).continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall _ _) measurableSet_ball Metric.ball_subset_closedBall
      measure_ball_lt_top.ne
  have hcv₂ : HasCompactSupport (fun x => ‖v x‖ ^ 2) :=
    hcv.comp_left (g := fun y : ℝ => ‖y‖ ^ 2) (by simp)
  have hiv := (hv.continuous.norm.pow 2).integrable_of_hasCompactSupport (μ := μ) hcv₂
  have hcd : HasCompactSupport (fderiv ℝ v) := hcv.fderiv (𝕜 := ℝ)
  have hcd₂ : HasCompactSupport (fun x => ‖fderiv ℝ v x‖ ^ 2) :=
    hcd.comp_left (g := fun y : E →L[ℝ] ℝ => ‖y‖ ^ 2) (by simp)
  have hidv := ((hv.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport
    (μ := μ) hcd₂
  have hvenergy : (∫ x, ‖v x‖ ^ 2 ∂μ) ≤ ∫ x in Metric.ball (0 : E) ρ, ‖u x‖ ^ 2 ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : E) ρ)
      (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (htv h)), norm_zero,
          zero_pow (by decide : 2 ≠ 0)])]
    apply integral_mono_ae hiv.integrableOn hiu
    exact Filter.Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _) (hnorm x) 2
  have hdenergy : (∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ) ≤
      2 * K ^ 2 * (∫ x in Metric.ball (0 : E) ρ, ‖u x‖ ^ 2 ∂μ) +
        2 * ∫ x in Metric.ball (0 : E) ρ, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball (0 : E) ρ)
      (fun x hx => by
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (htv h)), norm_zero,
          zero_pow (by decide : 2 ≠ 0)])]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiu.const_mul _) (hid.const_mul _)]
    apply integral_mono_ae hidv.integrableOn ((hiu.const_mul _).add (hid.const_mul _))
    apply Filter.Eventually.of_forall
    intro x
    change ‖fderiv ℝ v x‖ ^ 2 ≤ 2 * K ^ 2 * ‖u x‖ ^ 2 + 2 * ‖fderiv ℝ u x‖ ^ 2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hdv x) 2
    nlinarith [sq_nonneg (K * ‖u x‖ - ‖fderiv ℝ u x‖)]
  have hp0 : 0 < 2 * (p : ℝ) := mul_pos (by norm_num) hp.coe.symm.pos
  have hcp : HasCompactSupport (fun x => ‖v x‖ ^ (2 * (p : ℝ))) :=
    hcv.comp_left (g := fun y : ℝ => ‖y‖ ^ (2 * (p : ℝ))) (by simp [hp0.ne'])
  have hvp : Continuous (fun x => ‖v x‖ ^ (2 * (p : ℝ))) :=
    hv.continuous.norm.rpow_const (fun _ => Or.inr hp0.le)
  have hip := hvp.integrable_of_hasCompactSupport (μ := μ) hcp
  have hlow : (∫ x in Metric.ball (0 : E) (ρ / 2), ‖u x‖ ^ (2 * (p : ℝ)) ∂μ) ≤
      ∫ x, ‖v x‖ ^ (2 * (p : ℝ)) ∂μ := by
    calc
      _ = ∫ x in Metric.ball (0 : E) (ρ / 2), ‖v x‖ ^ (2 * (p : ℝ)) ∂μ := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        have hχx := Real.radialSmoothCutoff_eq_one hρ (Metric.ball_subset_closedBall hx)
        simp only [v, χ, hχx, one_mul]
      _ ≤ _ := integral_mono_measure Measure.restrict_le_self
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _) hip
  have hsob := integral_norm_rpow_le_energy_of_hasCompactSupport μ hv hcv hp
  calc
    _ ≤ (∫ x, ‖v x‖ ^ (2 * (p : ℝ)) ∂μ) ^ ((p : ℝ)⁻¹) :=
      Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hlow
        (inv_nonneg.mpr hp.coe.symm.nonneg)
    _ ≤ _ := hsob.trans (mul_le_mul_of_nonneg_left (by
      change _ ≤ (1 + 2 * K ^ 2) * _ + _
      linarith [hvenergy, hdenergy]) (NNReal.coe_nonneg _))

end DifferentialGeometry.Analysis.Sobolev
