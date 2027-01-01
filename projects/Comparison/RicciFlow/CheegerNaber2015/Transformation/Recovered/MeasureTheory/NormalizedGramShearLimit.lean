/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.ReferenceMeanNormalization
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.GramShearExteriorLimit
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.InnerProductSpace.ExteriorLastSlot

/-! Positive actual reference-wedge means give normalized triangular length and energy limits. -/
noncomputable section
open Finset
namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- Normalize the original last-slot wedge by its actual reference mean and
subtract the original mixed coefficients. Bounded coefficients and first Gram
convergence then give unit length and energy for the actual corrected vector.
Neither reference means nor mixed coefficients are assumed to converge. -/
theorem tendsto_normalized_corrected_length_and_energy_of_reference_wedge
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)] [∀ i x, FiniteDimensional ℝ (E i x)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {n : ℕ}
    (u : ∀ i x, Fin n → E i x) (w : ∀ i x, E i x) (c : ℕ → Fin n → ℝ)
    {A B C δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hδ : δ < 1)
    (hdata : ∀ᶠ i in atTop,
      (∀ᵐ x ∂μ i, ∀ a, ‖u i x a‖ ≤ A) ∧
      (∀ᵐ x ∂μ i, ‖w i x‖ ≤ B) ∧
      (∀ a, |c i a| ≤ C) ∧
      (∀ a, AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i)) ∧
      (∀ a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i)))
    (hmzero : ∀ a, Tendsto (fun i => ∫⁻ x,
      ENNReal.ofReal |inner ℝ (u i x a) (w i x) - c i a| ∂μ i) atTop (𝓝 0))
    (hGzero : ∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0)) :
    let F := fun i x => ‖exteriorPower.ιMulti ℝ (n + 1) (Fin.snoc (u i x) (w i x))‖
    let m := fun i => ∫ x, F i x ∂ν i
    (∀ᶠ i in atTop, Integrable (F i) (ν i) ∧ (∫ x, |F i x - 1| ∂ν i) ≤ δ) →
    (∀ᶠ i in atTop, AEMeasurable (F i) (μ i)) →
    Tendsto (fun i => ∫⁻ x, ‖F i x - m i‖ₑ ^ 2 ∂μ i) atTop (𝓝 0) →
    (∀ᶠ i in atTop, 0 < m i ∧ 0 < (m i)⁻¹ ∧
      (m i)⁻¹ ≤ (1 - δ)⁻¹ ∧ |(m i)⁻¹ - 1| ≤ δ / (1 - δ)) ∧
    (let v := fun i x => (m i)⁻¹ • (w i x - ∑ b, c i b • u i x b)
     Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖v i x‖ - 1| ∂μ i) atTop (𝓝 0) ∧
       Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖v i x‖ ^ 2 - 1| ∂μ i)
         atTop (𝓝 0)) := by
  classical
  dsimp only
  intro href hmeas hosc
  let F (i : ℕ) (x : X i) :=
    ‖exteriorPower.ιMulti ℝ (n + 1) (Fin.snoc (u i x) (w i x))‖
  let m (i : ℕ) := ∫ x, F i x ∂ν i
  let s (i : ℕ) := (m i)⁻¹
  let S := (1 - δ)⁻¹
  have hS : 0 ≤ S := inv_nonneg.mpr (by linarith)
  obtain ⟨hp, hunit⟩ := tendsto_unit_error_after_inverse_reference_mean
    μ ν F hδ href hmeas hosc
  refine ⟨hp, ?_⟩
  have hd : ∀ᶠ i in atTop,
      (∀ᵐ x ∂μ i, ∀ a, ‖u i x a‖ ≤ A) ∧
      (∀ᵐ x ∂μ i, ‖s i • w i x‖ ≤ S * B) ∧
      (∀ a, |s i * c i a| ≤ S * C) ∧
      (∀ a, AEMeasurable (fun x => inner ℝ (u i x a) (s i • w i x)) (μ i)) ∧
      (∀ a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i)) := by
    filter_upwards [hdata, hp] with i hi hpi
    have hs : 0 ≤ s i := hpi.2.1.le
    have hsS : s i ≤ S := hpi.2.2.1
    refine ⟨hi.1, ?_, ?_, ?_, hi.2.2.2.2⟩
    · filter_upwards [hi.2.1] with x hx
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
      exact mul_le_mul hsS hx (norm_nonneg _) hS
    · intro a
      rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_mul hsS (hi.2.2.1 a) (abs_nonneg _) hS
    · intro a
      simp only [real_inner_smul_right]
      exact (hi.2.2.2.1 a).const_mul (s i)
  have hm (a : Fin n) : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (u i x a) (s i • w i x) - s i * c i a| ∂μ i) atTop (𝓝 0) := by
    have hb : ∀ᶠ i in atTop,
        (∫⁻ x, ENNReal.ofReal
          |inner ℝ (u i x a) (s i • w i x) - s i * c i a| ∂μ i) ≤
        ENNReal.ofReal S * ∫⁻ x,
          ENNReal.ofReal |inner ℝ (u i x a) (w i x) - c i a| ∂μ i := by
      filter_upwards [hp] with i hi
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      dsimp only
      rw [real_inner_smul_right, ← mul_sub, abs_mul, abs_of_pos hi.2.1,
        ← ENNReal.ofReal_mul hS]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hi.2.2.1 (abs_nonneg _))
    have ht := ENNReal.Tendsto.const_mul (hmzero a)
      (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal S ≠ ⊤))
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le) hb
  have hf : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ (n + 1) (Fin.cons (s i • w i x) (u i x))‖ - 1|
        ∂μ i) atTop (𝓝 0) := by
    apply hunit.congr'
    filter_upwards [hp] with i hi
    apply lintegral_congr
    intro x
    change ENNReal.ofReal |s i * F i x - 1| = _
    dsimp only [F]
    rw [exteriorPower.ιMulti_cons_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos hi.2.1]
    rw [exteriorPower.norm_ιMulti_snoc_eq_norm_ιMulti_cons]
  have hh := tendsto_corrected_length_and_energy_zero_of_eventual_gram_exterior
    μ u (fun i x => s i • w i x) (fun i a => s i * c i a)
    hA (mul_nonneg hS hB) (mul_nonneg hS hC) hd hm hGzero hf
  simpa only [smul_sub, Finset.smul_sum, smul_smul, s, m, F] using hh
end MeasureTheory
