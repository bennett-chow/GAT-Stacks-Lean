/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.MeasureTheory.MeasurableMajorant
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SquareMeanAbsolute
import Mathlib.MeasureTheory.Function.L2Space

/-! Pointwise Borel majorants of root-mean-square errors on finite-mass regions. -/
open Set MeasureTheory Filter
open scoped ENNReal
namespace MeasureTheory

/-- A second-moment bound provides a Borel majorant everywhere, including on
exceptional sets, whose first moment on the same region has the sharp bound. -/
theorem exists_measurable_sqrt_majorant_of_mean_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : 0 < μ.real S) {f : X → ℝ} (hf : IntegrableOn f S μ)
    (hf0 : ∀ x, 0 ≤ f x) {ε : ℝ} (hε : 0 ≤ ε)
    (hmean : ∫ x in S, f x ∂μ ≤ ε ^ 2 * μ.real S) :
    ∃ G : X → ℝ≥0∞, Measurable G ∧ (∀ x, ENNReal.ofReal (Real.sqrt (f x)) ≤ G x) ∧
      (∫⁻ x in S, G x ∂μ) ≤ ENNReal.ofReal (ε * μ.real S) := by
  let ν := μ.restrict S
  let v := fun x => Real.sqrt (f x)
  have hm : 0 < ν.real univ := by simpa only [ν, measureReal_restrict_apply_univ] using hS
  let : IsFiniteMeasure ν := ⟨by
    exact lt_top_iff_ne_top.mpr (ENNReal.toReal_pos_iff.mp hm).2.ne⟩
  have hv : AEStronglyMeasurable v ν :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hsq : (fun x => v x ^ 2) = f := funext fun x => Real.sq_sqrt (hf0 x)
  have hv2 : Integrable (fun x => v x ^ 2) ν := hsq ▸ hf
  have hv1 := ((memLp_two_iff_integrable_sq hv).mpr hv2).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have h := integral_abs_le_mul_measureReal_of_integral_sq_le ν v hv1 hv2 hm hε (by
    simpa only [hsq, ν, measureReal_restrict_apply_univ] using hmean)
  have habs : (fun x => |v x|) = v := funext fun _ => abs_of_nonneg (Real.sqrt_nonneg _)
  rw [habs, show ν.real univ = μ.real S from measureReal_restrict_apply_univ _] at h
  obtain ⟨G, hG, hGge, hGeq⟩ := hv.aemeasurable.ennreal_ofReal.exists_measurable_ge_ae_eq_ennreal
  refine ⟨G, hG, hGge, ?_⟩
  calc
    _ = ∫⁻ x, ENNReal.ofReal (v x) ∂ν := lintegral_congr_ae hGeq.symm
    _ = ENNReal.ofReal (∫ x, v x ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal hv1
        (Eventually.of_forall fun x => Real.sqrt_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h

end MeasureTheory
