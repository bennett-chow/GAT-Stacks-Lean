/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.LinearAlgebra.TriangularQuantitative
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.MeanGram
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage

/-! Positive triangular comparison on nested sets with relative mass control. -/
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal ProbabilityTheory Matrix.Norms.Operator
namespace Matrix
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

private theorem integrable_congruence_entries (F : X → Matrix (Fin n) (Fin n) ℝ)
    (hint : ∀ i j, Integrable (fun x => F x i j) μ) (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : Integrable (fun x => (A * F x * A.transpose) i j) μ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro b _
  exact ((hint b a).const_mul (A i b)).mul_const (A j a)

private theorem mean_congruence_entry_error [IsProbabilityMeasure μ]
    (F : X → Matrix (Fin n) (Fin n) ℝ) (hint : ∀ i j, Integrable (fun x => F x i j) μ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |(A * Matrix.of (fun a b => ∫ x, F x a b ∂μ) * A.transpose) i j -
        if i = j then 1 else 0| ≤
      ∫ x, |(A * F x * A.transpose) i j - if i = j then 1 else 0| ∂μ := by
  have hm := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i j)
    (Matrix.integral_congruence F hint A)
  change (∫ x, (A * F x * A.transpose) i j ∂μ) =
    (A * Matrix.of (fun a b => ∫ x, F x a b ∂μ) * A.transpose) i j at hm
  rw [← hm]
  have heq : (∫ x, (A * F x * A.transpose) i j - if i = j then 1 else 0 ∂μ) =
      (∫ x, (A * F x * A.transpose) i j ∂μ) - if i = j then 1 else 0 := by
    rw [integral_sub (integrable_congruence_entries F hint A i j) (integrable_const _)]
    simp
  rw [← heq]
  exact abs_integral_le_integral_abs

/-- Relative mass doubling and the actual normalized Gram errors on nested
sets imply multiplicative comparison of positive triangular transformations.
The constants are independent of the absolute masses of the sets. -/
theorem linfty_norm_transitions_sub_one_le_of_nested_mean_gram_errors
    {S L : Set X} (hsub : S ⊆ L) (hS0 : μ S ≠ 0) (hSfin : μ S ≠ ∞)
    (hLfin : μ L ≠ ∞) {D ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (n : ℝ) * (D * ε) ≤ 1 / 2)
    (hmass : μ L ≤ ENNReal.ofReal D * μ S)
    (F : X → Matrix (Fin n) (Fin n) ℝ) (hF : ∀ᵐ x ∂μ[|L], (F x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => F x i j) μ[|L])
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ i, 0 < A i i) (hBp : ∀ i, 0 < B i i)
    (hA : ∀ i j, (∫ x, |(A * F x * A.transpose) i j - if i = j then 1 else 0|
      ∂μ[|S]) ≤ ε)
    (hB : ∀ i j, (∫ x, |(B * F x * B.transpose) i j - if i = j then 1 else 0|
      ∂μ[|L]) ≤ ε) :
    ‖A * B⁻¹ - 1‖ ≤
      (8 * (n : ℝ) ^ 3 * (1 + (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) ^ n)) *
        (D * ε) ∧
    ‖B * A⁻¹ - 1‖ ≤
      (8 * (n : ℝ) ^ 3 * (1 + (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) ^ n)) *
        (D * ε) := by
  have hD : 1 ≤ D := by
    apply ENNReal.one_le_ofReal.mp
    apply (ENNReal.mul_le_mul_iff_left hS0 hSfin).mp
    simpa only [one_mul] using (measure_mono hsub).trans hmass
  have hD0 : 0 ≤ D := le_trans (by norm_num) hD
  have hL0 : μ L ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (pos_iff_ne_zero.mpr hS0) (measure_mono hsub))
  let : IsProbabilityMeasure μ[|S] := cond_isProbabilityMeasure_of_finite hS0 hSfin
  let : IsProbabilityMeasure μ[|L] := cond_isProbabilityMeasure_of_finite hL0 hLfin
  have hmeas := cond_le_smul_cond_of_mass_le hsub hS0 hSfin hLfin hmass
  have hintS (i j : Fin n) : Integrable (fun x => F x i j) μ[|S] :=
    ((hint i j).smul_measure (by simp : ENNReal.ofReal D ≠ ∞)).mono_measure hmeas
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => ∫ x, F x i j ∂μ[|S])
  have hG : G.PosSemidef :=
    posSemidef_integral_of_ae F hintS
      ((Measure.absolutelyContinuous_of_le_smul hmeas).ae_le hF)
  have hAG (i j : Fin n) : |(A * G * A.transpose) i j - if i = j then 1 else 0| ≤ D * ε :=
    (mean_congruence_entry_error F hintS A i j).trans
      ((hA i j).trans (le_mul_of_one_le_left hε hD))
  have hBG (i j : Fin n) : |(B * G * B.transpose) i j - if i = j then 1 else 0| ≤ D * ε := by
    apply (mean_congruence_entry_error F hintS B i j).trans
    exact integral_cond_le_of_mass_le hsub hS0 hSfin hLfin hD0 hmass
      (fun x => |(B * F x * B.transpose) i j - if i = j then 1 else 0|)
      (fun _ => abs_nonneg _)
      ((integrable_congruence_entries F hint B i j).sub (integrable_const _)).abs (hB i j)
  exact ⟨linfty_norm_transition_sub_one_le_of_gram_close hG hAt hBt hAp hBp
    (mul_nonneg hD0 hε) hsmall hAG hBG,
    linfty_norm_transition_sub_one_le_of_gram_close hG hBt hAt hBp hAp
      (mul_nonneg hD0 hε) hsmall hBG hAG⟩
/-- Forward multiplicative comparison on nested normalized domains. -/
theorem linfty_norm_transition_sub_one_le_of_nested_mean_gram_errors
    {S L : Set X} (hsub : S ⊆ L) (hS0 : μ S ≠ 0) (hSfin : μ S ≠ ∞)
    (hLfin : μ L ≠ ∞) {D ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : (n : ℝ) * (D * ε) ≤ 1 / 2)
    (hmass : μ L ≤ ENNReal.ofReal D * μ S)
    (F : X → Matrix (Fin n) (Fin n) ℝ) (hF : ∀ᵐ x ∂μ[|L], (F x).PosSemidef)
    (hint : ∀ i j, Integrable (fun x => F x i j) μ[|L])
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ i, 0 < A i i) (hBp : ∀ i, 0 < B i i)
    (hA : ∀ i j, (∫ x, |(A * F x * A.transpose) i j - if i = j then 1 else 0|
      ∂μ[|S]) ≤ ε)
    (hB : ∀ i j, (∫ x, |(B * F x * B.transpose) i j - if i = j then 1 else 0|
      ∂μ[|L]) ≤ ε) :
    ‖A * B⁻¹ - 1‖ ≤
      (8 * (n : ℝ) ^ 3 * (1 + (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) ^ n)) *
        (D * ε) := by
  exact (linfty_norm_transitions_sub_one_le_of_nested_mean_gram_errors
    hsub hS0 hSfin hLfin hε hsmall hmass F hF hint hAt hBt hAp hBp hA hB).1
end Matrix
