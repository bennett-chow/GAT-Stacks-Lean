/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.GramShearLimit
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.LinearAlgebra.ExteriorShear

/-! Corrected vector length and energy from the original augmented exterior product. -/
noncomputable section
open Finset
namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- Bounded first-frame corrections, centered mixed decay, first Gram convergence
and the original augmented exterior norm give corrected length and energy limits.
The coefficients need not converge, and the first frame may have rank zero. -/
theorem tendsto_corrected_length_and_energy_zero_of_gram_exterior
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)] [∀ i x, FiniteDimensional ℝ (E i x)]
    (μ : ∀ i, Measure (X i)) {n : ℕ}
    (u : ∀ i x, Fin n → E i x) (w : ∀ i x, E i x) (c : ℕ → Fin n → ℝ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ i, ∀ᵐ x ∂μ i, ∀ a, ‖u i x a‖ ≤ A)
    (hw : ∀ i, ∀ᵐ x ∂μ i, ‖w i x‖ ≤ B)
    (hc : ∀ i a, |c i a| ≤ C)
    (hm : ∀ i a, AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i))
    (hG : ∀ i a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i))
    (hmzero : ∀ a, Tendsto (fun i => ∫⁻ x,
      ENNReal.ofReal |inner ℝ (u i x a) (w i x) - c i a| ∂μ i) atTop (𝓝 0))
    (hGzero : ∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0))
    (hfull : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ (n + 1) (Fin.cons (w i x) (u i x))‖ - 1| ∂μ i)
        atTop (𝓝 0)) :
    let v := fun i x => w i x - ∑ b, c i b • u i x b
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖v i x‖ - 1| ∂μ i) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖v i x‖ ^ 2 - 1| ∂μ i) atTop (𝓝 0) := by
  classical
  let v (i : ℕ) (x : X i) := w i x - ∑ b, c i b • u i x b
  dsimp only
  have hv : ∀ i, ∀ᵐ x ∂μ i, ‖v i x‖ ≤ B + C * ((n : ℝ) * A) := by
    intro i
    filter_upwards [hu i, hw i] with x hux hwx
    apply (InnerProductSpace.norm_sub_sum_smul_le_of_coefficients
      (u i x) (w i x) (c i) (hc i)).trans
    apply add_le_add hwx
    apply mul_le_mul_of_nonneg_left _ hC
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun a _ => hux a)
  have hvm (i : ℕ) (a : Fin n) :
      AEMeasurable (fun x => inner ℝ (u i x a) (v i x)) (μ i) := by
    have heq (x : X i) : inner ℝ (u i x a) (v i x) =
        inner ℝ (u i x a) (w i x) - ∑ b, c i b * inner ℝ (u i x a) (u i x b) := by
      simp only [v, inner_sub_right, inner_sum, real_inner_smul_right]
    simp_rw [heq]
    exact (hm i a).sub (Finset.aemeasurable_fun_sum Finset.univ fun b _ =>
      (hG i a b).const_mul (c i b))
  have hvmzero := tendsto_mixed_gram_sub_sum_smul_zero μ u w c hC
    (Eventually.of_forall hc) (Eventually.of_forall hG) hmzero hGzero
  have hvfull : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ (n + 1) (Fin.cons (v i x) (u i x))‖ - 1| ∂μ i)
        atTop (𝓝 0) := by
    simpa only [v, exteriorPower.ιMulti_cons_sub_sum_smul] using hfull
  exact (tendsto_projection_norm_and_length_errors_zero_of_bounded_gram_exterior
    μ u v (by positivity) hv hvm hG hvmzero hGzero hA hu hvfull).2
/-- Eventual local bounds and measurability suffice for the same corrected
length and energy limits. This version applies directly on fixed balls in a
varying geometric sequence, with no assumptions on finitely many early stages. -/
theorem tendsto_corrected_length_and_energy_zero_of_eventual_gram_exterior
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)] [∀ i x, FiniteDimensional ℝ (E i x)]
    (μ : ∀ i, Measure (X i)) {n : ℕ}
    (u : ∀ i x, Fin n → E i x) (w : ∀ i x, E i x) (c : ℕ → Fin n → ℝ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hdata : ∀ᶠ i in atTop,
      (∀ᵐ x ∂μ i, ∀ a, ‖u i x a‖ ≤ A) ∧
      (∀ᵐ x ∂μ i, ‖w i x‖ ≤ B) ∧
      (∀ a, |c i a| ≤ C) ∧
      (∀ a, AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i)) ∧
      (∀ a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i)))
    (hmzero : ∀ a, Tendsto (fun i => ∫⁻ x,
      ENNReal.ofReal |inner ℝ (u i x a) (w i x) - c i a| ∂μ i) atTop (𝓝 0))
    (hGzero : ∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0))
    (hfull : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ (n + 1) (Fin.cons (w i x) (u i x))‖ - 1| ∂μ i)
        atTop (𝓝 0)) :
    let v := fun i x => w i x - ∑ b, c i b • u i x b
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖v i x‖ - 1| ∂μ i) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖v i x‖ ^ 2 - 1| ∂μ i) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨N, hN⟩ := eventually_atTop.mp hdata
  have hd (i : ℕ) := hN (i + N) (Nat.le_add_left N i)
  have ht := tendsto_corrected_length_and_energy_zero_of_gram_exterior
    (fun i => μ (i + N)) (fun i => u (i + N)) (fun i => w (i + N))
    (fun i => c (i + N)) hA hB hC (fun i => (hd i).1)
    (fun i => (hd i).2.1) (fun i => (hd i).2.2.1)
    (fun i => (hd i).2.2.2.1) (fun i => (hd i).2.2.2.2)
    (fun a => (tendsto_add_atTop_iff_nat N).mpr (hmzero a))
    (fun a b => (tendsto_add_atTop_iff_nat N).mpr (hGzero a b))
    ((tendsto_add_atTop_iff_nat N).mpr hfull)
  exact ⟨(tendsto_add_atTop_iff_nat N).mp ht.1, (tendsto_add_atTop_iff_nat N).mp ht.2⟩
end MeasureTheory
