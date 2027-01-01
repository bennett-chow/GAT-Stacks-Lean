/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.DeterminantDifference
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.InnerProductSpace.ExteriorGramError
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Quantitative first-moment control of actual exterior norms by Gram errors. -/
noncomputable section
open Filter Finset
namespace MeasureTheory
universe u v

/-- A uniform vector bound converts the actual integrable Gram errors into an
integrable exterior norm and a quantitative first-moment error. The constant is
chosen before the measure space and the varying inner-product fibers. -/
theorem exists_nonneg_integral_exterior_error_bound
    (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : Type u) [MeasurableSpace X] (V : X → Type v)
      [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
      [∀ x, FiniteDimensional ℝ (V x)] (μ : Measure X) [IsFiniteMeasure μ]
      (w : ∀ x, Fin k → V x),
      (∀ a b, Integrable (fun x => inner ℝ (w x a) (w x b) -
        if a = b then 1 else 0) μ) →
      (∀ᵐ x ∂μ, ∀ a, ‖w x a‖ ≤ B) →
      Integrable (fun x => ‖exteriorPower.ιMulti ℝ k (w x)‖) μ ∧
      (∫ x, |‖exteriorPower.ιMulti ℝ k (w x)‖ - 1| ∂μ) ≤
        C * ∑ a, ∑ b, ∫ x, |inner ℝ (w x a) (w x b) -
          if a = b then 1 else 0| ∂μ := by
  classical
  obtain ⟨C, hC, hdet⟩ := Matrix.exists_nonneg_det_sub_le_sum_entries k
    (R := max 1 (B ^ 2)) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro X _ V _ _ _ μ _ w hi hw
  let F : X → ℝ := fun x => ‖exteriorPower.ιMulti ℝ k (w x)‖
  let e : Fin k → Fin k → X → ℝ := fun a b x =>
    inner ℝ (w x a) (w x b) - if a = b then 1 else 0
  have he (a b : Fin k) : Integrable (e a b) μ := hi a b
  have hG (a b : Fin k) : AEMeasurable (fun x => inner ℝ (w x a) (w x b)) μ := by
    simpa only [sub_add_cancel] using
      (hi a b).aestronglyMeasurable.aemeasurable.add_const (if a = b then 1 else 0)
  have hgram : AEMeasurable (fun x => Matrix.gram ℝ (w x)) μ := by
    apply AEMeasurable.of_eval
    intro a
    apply AEMeasurable.of_eval
    intro b
    exact hG a b
  have hFm : AEStronglyMeasurable F μ := by
    have hd : AEMeasurable (fun x => (Matrix.gram ℝ (w x)).det) μ :=
      continuous_id.matrix_det.measurable.comp_aemeasurable hgram
    have heq : F = fun x => Real.sqrt (Matrix.gram ℝ (w x)).det := by
      funext x
      rw [← exteriorPower.inner_ιMulti_self, real_inner_self_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    rw [heq]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable hd).aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂μ, |F x - 1| ≤ C * ∑ a, ∑ b, |e a b x| := by
    filter_upwards [hw] with x hx
    have hbound (a b : Fin k) : |(Matrix.gram ℝ (w x)) a b| ≤ max 1 (B ^ 2) := by
      change |inner ℝ (w x a) (w x b)| ≤ _
      calc
        _ ≤ ‖w x a‖ * ‖w x b‖ := abs_real_inner_le_norm _ _
        _ ≤ B * B := mul_le_mul (hx a) (hx b) (norm_nonneg _) hB
        _ = B ^ 2 := by ring
        _ ≤ max 1 (B ^ 2) := le_max_right _ _
    have hidentity (a b : Fin k) : |(1 : Matrix (Fin k) (Fin k) ℝ) a b| ≤
        max 1 (B ^ 2) := by
      by_cases h : a = b
      · subst b
        simp
      · simp [h, le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left 1 (B ^ 2))]
    have hh := hdet (Matrix.gram ℝ (w x)) 1 hbound hidentity
    have hh' : |(Matrix.gram ℝ (w x)).det - 1| ≤ C * ∑ a, ∑ b, |e a b x| := by
      simpa only [Matrix.det_one, Matrix.gram, Matrix.of_apply, Matrix.one_apply, e] using hh
    exact (exteriorPower.abs_norm_ιMulti_sub_one_le_abs_gram_det_sub_one (w x)).trans hh'
  have hrow (a : Fin k) : Integrable (fun x => ∑ b, |e a b x|) μ :=
    integrable_finsetSum _ fun b _ => (he a b).abs
  have hmajor : Integrable (fun x => C * ∑ a, ∑ b, |e a b x|) μ :=
    (integrable_finsetSum _ fun a _ => hrow a).const_mul C
  have hdiff : Integrable (fun x => F x - 1) μ := by
    have hm : AEStronglyMeasurable (fun x => F x - 1) μ :=
      hFm.sub aestronglyMeasurable_const
    exact hmajor.mono' hm (by simpa only [Real.norm_eq_abs] using hpoint)
  have hF : Integrable F μ := by
    have hi : Integrable (fun x => (F x - 1) + 1) μ := hdiff.add (integrable_const 1)
    simpa only [sub_add_cancel] using hi
  refine ⟨hF, ?_⟩
  have hineq := integral_mono_ae hdiff.abs hmajor hpoint
  have heq : (∫ x, C * ∑ a, ∑ b, |e a b x| ∂μ) =
      C * ∑ a, ∑ b, ∫ x, |e a b x| ∂μ := by
    rw [integral_const_mul, integral_finsetSum _ fun a _ => hrow a]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    exact integral_finsetSum _ fun b _ => (he a b).abs
  exact hineq.trans_eq heq
end MeasureTheory
