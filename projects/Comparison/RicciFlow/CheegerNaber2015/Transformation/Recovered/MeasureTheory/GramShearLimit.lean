/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.InnerProductSpace.GramShear
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.GramExteriorLimit

/-! Vanishing centered mixed entries become vanishing corrected mixed entries. -/
noncomputable section
open Finset
namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- On varying original measure spaces and vector fibers, bounded source-index
coefficients cancel mixed entries asymptotically when the first Gram tends to the
identity. No convergence of those coefficients is required. -/
theorem tendsto_mixed_gram_sub_sum_smul_zero
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)]
    (μ : ∀ i, Measure (X i)) {n : ℕ}
    (u : ∀ i x, Fin n → E i x) (w : ∀ i x, E i x) (c : ℕ → Fin n → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ᶠ i in atTop, ∀ a, |c i a| ≤ C)
    (hG : ∀ᶠ i in atTop, ∀ a b,
      AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i))
    (hmzero : ∀ a, Tendsto (fun i => ∫⁻ x,
      ENNReal.ofReal |inner ℝ (u i x a) (w i x) - c i a| ∂μ i) atTop (𝓝 0))
    (hGzero : ∀ a b, Tendsto (fun i => ∫⁻ x,
      ENNReal.ofReal |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0|
        ∂μ i) atTop (𝓝 0)) :
    ∀ a, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (u i x a) (w i x - ∑ b, c i b • u i x b)| ∂μ i) atTop (𝓝 0) := by
  classical
  intro a
  let d (i : ℕ) (x : X i) (b : Fin n) :=
    ENNReal.ofReal |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0|
  have hb : ∀ᶠ i in atTop,
      (∫⁻ x, ENNReal.ofReal |inner ℝ (u i x a)
        (w i x - ∑ b, c i b • u i x b)| ∂μ i) ≤
      (∫⁻ x, ENNReal.ofReal |inner ℝ (u i x a) (w i x) - c i a| ∂μ i) +
        ENNReal.ofReal C * ∑ b, ∫⁻ x, d i x b ∂μ i := by
    filter_upwards [hc, hG] with i hci hGi
    have hd (b : Fin n) : AEMeasurable (fun x => d i x b) (μ i) :=
      ((hGi a b).sub_const (if a = b then 1 else 0)).abs.ennreal_ofReal
    have hs : AEMeasurable (fun x => ENNReal.ofReal C * ∑ b, d i x b) (μ i) :=
      (Finset.aemeasurable_fun_sum Finset.univ fun b _ => hd b).const_mul _
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal |inner ℝ (u i x a) (w i x) - c i a| +
          ENNReal.ofReal C * ∑ b, d i x b ∂μ i := by
        apply lintegral_mono
        intro x
        have hp := InnerProductSpace.abs_inner_sub_sum_smul_le_gram_errors
          (u i x) (w i x) (c i) hci a
        apply (ENNReal.ofReal_le_ofReal hp).trans_eq
        rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hC
          (Finset.sum_nonneg fun b _ => abs_nonneg _)), ENNReal.ofReal_mul hC,
          ENNReal.ofReal_sum_of_nonneg (fun b _ => abs_nonneg _)]
      _ = _ := by
        rw [lintegral_add_right' _ hs, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ (fun b _ => hd b)]
  have hz := tendsto_finsetSum Finset.univ fun b _ => hGzero a b
  simp only [sum_const_zero] at hz
  have ht : Tendsto (fun i =>
      (∫⁻ x, ENNReal.ofReal |inner ℝ (u i x a) (w i x) - c i a| ∂μ i) +
        ENNReal.ofReal C * ∑ b, ∫⁻ x, d i x b ∂μ i) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hmzero a).add
      (ENNReal.Tendsto.const_mul hz (Or.inr ENNReal.ofReal_ne_top))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) hb
end MeasureTheory
