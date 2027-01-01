/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.NormalizedGramShearLimit
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.ReferenceGramShearLimit

/-! Actual mixed and wedge reference means normalize the entire original Gram family. -/
noncomputable section
open Finset
namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- Subtract the actual mixed reference means and divide by the actual wedge
reference mean. The full corrected Gram matrix tends to the identity in first
mean. Observation, mixed-reference and wedge-reference probability measures may
differ, and neither reference means nor correction coefficients need converge. -/
theorem tendsto_normalized_reference_shear_gram_error
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)] [∀ i x, FiniteDimensional ℝ (E i x)]
    (μ ν ρ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ρ i)] {n : ℕ}
    (u : ∀ i x, Fin n → E i x) (w : ∀ i x, E i x)
    {A B ε δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε) (hδ : δ < 1)
    (hdata : ∀ᶠ i in atTop,
      (∀ᵐ x ∂μ i, ∀ a, ‖u i x a‖ ≤ A) ∧
      (∀ᵐ x ∂μ i, ‖w i x‖ ≤ B) ∧
      (∀ a, AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i)) ∧
      (∀ a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i)))
    (href : ∀ᶠ i in atTop, ∀ a,
      MemLp (fun x => inner ℝ (u i x a) (w i x)) 2 (ν i) ∧
        (∫ x, (inner ℝ (u i x a) (w i x)) ^ 2 ∂ν i) ≤ ε ^ 2)
    (hGzero : ∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0)) :
    let c := fun i a => ∫ y, inner ℝ (u i y a) (w i y) ∂ν i
    let F := fun i x => ‖exteriorPower.ιMulti ℝ (n + 1) (Fin.snoc (u i x) (w i x))‖
    let m := fun i => ∫ x, F i x ∂ρ i
    let v : ∀ i x, Fin (n + 1) → E i x := fun i x => Fin.snoc (u i x)
      ((m i)⁻¹ • (w i x - ∑ b, c i b • u i x b))
    (∀ a, Tendsto (fun i => ∫⁻ x,
      ‖inner ℝ (u i x a) (w i x) - c i a‖ₑ ^ 2 ∂μ i) atTop (𝓝 0)) →
    (∀ᶠ i in atTop, Integrable (F i) (ρ i) ∧ (∫ x, |F i x - 1| ∂ρ i) ≤ δ) →
    (∀ᶠ i in atTop, AEMeasurable (F i) (μ i)) →
    Tendsto (fun i => ∫⁻ x, ‖F i x - m i‖ₑ ^ 2 ∂μ i) atTop (𝓝 0) →
    (∀ᶠ i in atTop, (∀ a, |c i a| ≤ ε) ∧ 0 < m i ∧ 0 < (m i)⁻¹ ∧
      (m i)⁻¹ ≤ (1 - δ)⁻¹ ∧ |(m i)⁻¹ - 1| ≤ δ / (1 - δ)) ∧
    ∀ a b : Fin (n + 1), Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (v i x a) (v i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0) := by
  classical
  dsimp only
  intro hosc hrefF hFmeas hFosc
  let c := fun i a => ∫ y, inner ℝ (u i y a) (w i y) ∂ν i
  let F := fun i x => ‖exteriorPower.ιMulti ℝ (n + 1) (Fin.snoc (u i x) (w i x))‖
  let m := fun i => ∫ x, F i x ∂ρ i
  let v : ∀ i x, Fin (n + 1) → E i x := fun i x => Fin.snoc (u i x)
    ((m i)⁻¹ • (w i x - ∑ b, c i b • u i x b))
  have hm : ∀ᶠ i in atTop, ∀ a,
      AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i) :=
    hdata.mono fun _ hi => hi.2.2.1
  have hG : ∀ᶠ i in atTop, ∀ a b,
      AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i) :=
    hdata.mono fun _ hi => hi.2.2.2
  obtain ⟨hc, hcross⟩ := tendsto_mixed_gram_sub_reference_means_zero
    μ ν u w hε href hm hG hGzero hosc
  have hmzero (a : Fin n) : Tendsto (fun i => ∫⁻ x,
      ENNReal.ofReal |inner ℝ (u i x a) (w i x) - c i a| ∂μ i) atTop (𝓝 0) := by
    have hmeas : ∀ᶠ i in atTop,
        AEMeasurable (fun x => ‖inner ℝ (u i x a) (w i x) - c i a‖ₑ) (μ i) := by
      filter_upwards [hm] with i hi
      exact ((hi a).sub_const (c i a)).enorm
    have hh := tendsto_lintegral_zero_of_square_mean_zero μ
      (fun i x => ‖inner ℝ (u i x a) (w i x) - c i a‖ₑ) hmeas (hosc a)
    simpa only [← ofReal_norm, Real.norm_eq_abs] using hh
  have hd : ∀ᶠ i in atTop,
      (∀ᵐ x ∂μ i, ∀ a, ‖u i x a‖ ≤ A) ∧
      (∀ᵐ x ∂μ i, ‖w i x‖ ≤ B) ∧
      (∀ a, |c i a| ≤ ε) ∧
      (∀ a, AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i)) ∧
      (∀ a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i)) := by
    filter_upwards [hdata, hc] with i hi hci
    exact ⟨hi.1, hi.2.1, hci, hi.2.2.1, hi.2.2.2⟩
  obtain ⟨hp, hunit⟩ := tendsto_normalized_corrected_length_and_energy_of_reference_wedge
    μ ρ u w c hA hB hε hδ hd hmzero hGzero hrefF hFmeas hFosc
  refine ⟨hc.and hp, ?_⟩
  let S := (1 - δ)⁻¹
  have hS : 0 ≤ S := inv_nonneg.mpr (by linarith)
  have hscaled (a : Fin n) : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (u i x a) ((m i)⁻¹ • (w i x - ∑ b, c i b • u i x b))| ∂μ i)
        atTop (𝓝 0) := by
    have hb : ∀ᶠ i in atTop,
        (∫⁻ x, ENNReal.ofReal
          |inner ℝ (u i x a) ((m i)⁻¹ • (w i x - ∑ b, c i b • u i x b))| ∂μ i) ≤
        ENNReal.ofReal S * ∫⁻ x, ENNReal.ofReal
          |inner ℝ (u i x a) (w i x - ∑ b, c i b • u i x b)| ∂μ i := by
      filter_upwards [hp] with i hi
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      dsimp only
      rw [real_inner_smul_right, abs_mul, abs_of_pos hi.2.1, ← ENNReal.ofReal_mul hS]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hi.2.2.1 (abs_nonneg _))
    have ht := ENNReal.Tendsto.const_mul (hcross a)
      (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal S ≠ ⊤))
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le) hb
  change ∀ a b : Fin (n + 1), Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
    |inner ℝ (v i x a) (v i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0)
  intro a b
  refine Fin.lastCases ?_ (fun a => ?_) a
  · refine Fin.lastCases ?_ (fun b => ?_) b
    · simpa only [v, Fin.snoc_last, ite_true, real_inner_self_eq_norm_sq] using hunit.2
    · simpa only [v, Fin.snoc_last, Fin.snoc_castSucc,
        (Fin.castSucc_ne_last b).symm, ite_false, sub_zero, real_inner_comm] using hscaled b
  · refine Fin.lastCases ?_ (fun b => ?_) b
    · simpa only [v, Fin.snoc_last, Fin.snoc_castSucc,
        Fin.castSucc_ne_last a, ite_false, sub_zero] using hscaled a
    · simpa only [v, Fin.snoc_castSucc, Fin.castSucc_inj] using hGzero a b
end MeasureTheory
