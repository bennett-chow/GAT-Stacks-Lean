/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.DeterminantDifference
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.InnerProductSpace.ExteriorGramError
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.ExteriorLimit

/-! Bounded Gram convergence supplies base exterior-volume and last-vector length limits. -/
noncomputable section
open Finset

namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- Uniformly bounded frames whose Gram entries converge in L1 to the identity
have unit exterior-volume error tending to zero, including rank-changing frames. -/
theorem tendsto_lintegral_norm_ιMulti_sub_one_zero_of_bounded_gram
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)] [∀ i x, FiniteDimensional ℝ (E i x)]
    (μ : ∀ i, Measure (X i)) {n : ℕ} (u : ∀ i x, Fin n → E i x)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, ∀ᵐ x ∂μ i, ∀ a, ‖u i x a‖ ≤ B)
    (hG : ∀ i a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i))
    (hGzero : ∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ n (u i x)‖ - 1| ∂μ i) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, hc⟩ := Matrix.exists_nonneg_det_sub_le_sum_entries n
    (show 0 ≤ max (B ^ 2) 1 by positivity)
  let d (i : ℕ) (x : X i) (a b : Fin n) :=
    ENNReal.ofReal |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0|
  have hd (i : ℕ) (a b : Fin n) : AEMeasurable (fun x => d i x a b) (μ i) :=
    ((hG i a b).sub_const (if a = b then 1 else 0)).abs.ennreal_ofReal
  have hbound (i : ℕ) : (∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ n (u i x)‖ - 1| ∂μ i) ≤
      ENNReal.ofReal C * ∑ a, ∑ b, ∫⁻ x, d i x a b ∂μ i := by
    have hp : ∀ᵐ x ∂μ i, ENNReal.ofReal
        |‖exteriorPower.ιMulti ℝ n (u i x)‖ - 1| ≤
        ENNReal.ofReal C * ∑ a, ∑ b, d i x a b := by
      filter_upwards [hu i] with x hx
      have hgram (a b : Fin n) : |(Matrix.gram ℝ (u i x)) a b| ≤ max (B ^ 2) 1 := by
        apply (abs_real_inner_le_norm _ _).trans
        exact (mul_le_mul (hx a) (hx b) (norm_nonneg _) hB).trans
          (by nlinarith [le_max_left (B ^ 2) (1 : ℝ)])
      have hid (a b : Fin n) : |(1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ max (B ^ 2) 1 := by
        by_cases hab : a = b
        · simp only [Matrix.one_apply, hab, ite_true, abs_one]
          exact le_max_right _ _
        · simp only [Matrix.one_apply, hab, ite_false, abs_zero]
          positivity
      have hh := (exteriorPower.abs_norm_ιMulti_sub_one_le_abs_gram_det_sub_one
        (u i x)).trans (by simpa only [Matrix.det_one] using
          (hc (Matrix.gram ℝ (u i x)) 1 hgram hid))
      apply (ENNReal.ofReal_le_ofReal hh).trans_eq
      rw [ENNReal.ofReal_mul hC]
      congr 1
      simp only [Matrix.gram_apply, Matrix.one_apply]
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => sum_nonneg fun b _ => abs_nonneg _)]
      congr 1
      funext a
      exact ENNReal.ofReal_sum_of_nonneg fun b _ => abs_nonneg _
    apply (lintegral_mono_ae hp).trans_eq
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum' _ (fun a _ =>
        Finset.aemeasurable_fun_sum Finset.univ fun b _ => hd i a b)]
    congr 1
    apply sum_congr rfl
    intro a _
    exact lintegral_finsetSum' _ fun b _ => hd i a b
  have hzero := tendsto_finsetSum Finset.univ fun a _ =>
    tendsto_finsetSum Finset.univ fun b _ => hGzero a b
  simp only [sum_const_zero] at hzero
  have hh : Tendsto (fun i => ENNReal.ofReal C * ∑ a, ∑ b, ∫⁻ x, d i x a b ∂μ i)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul hzero (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => bot_le) hbound

/-- Bounded first-frame vectors, their Gram limits, mixed limits and the single
augmented exterior-norm limit imply full last-vector length and energy limits. -/
theorem tendsto_projection_norm_and_length_errors_zero_of_bounded_gram_exterior
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)] [∀ i x, FiniteDimensional ℝ (E i x)]
    (μ : ∀ i, Measure (X i)) {n : ℕ}
    (u : ∀ i x, Fin n → E i x) (w : ∀ i x, E i x) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i, ∀ᵐ x ∂μ i, ‖w i x‖ ≤ B)
    (hm : ∀ i a, AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i))
    (hG : ∀ i a b, AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i))
    (hmzero : ∀ a, Tendsto
      (fun i => ∫⁻ x, ENNReal.ofReal |inner ℝ (u i x a) (w i x)| ∂μ i) atTop (𝓝 0))
    (hGzero : ∀ a b, Tendsto
      (fun i => ∫⁻ x, ENNReal.ofReal
        |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0))
    {A : ℝ} (hA : 0 ≤ A) (hu : ∀ i, ∀ᵐ x ∂μ i, ∀ a, ‖u i x a‖ ≤ A)
    (hfull : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |‖exteriorPower.ιMulti ℝ (n + 1) (Fin.cons (w i x) (u i x))‖ - 1| ∂μ i)
        atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      ‖(Submodule.span ℝ (Set.range (u i x))).starProjection (w i x)‖ ∂μ i)
      atTop (𝓝 0) ∧
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖w i x‖ - 1| ∂μ i) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |‖w i x‖ ^ 2 - 1| ∂μ i) atTop (𝓝 0) := by
  exact tendsto_projection_norm_and_length_errors_zero_of_exterior_norms μ u w hB hw hm hG
    hmzero hGzero (tendsto_lintegral_norm_ιMulti_sub_one_zero_of_bounded_gram μ u hA hu hG hGzero)
    hfull

end MeasureTheory
