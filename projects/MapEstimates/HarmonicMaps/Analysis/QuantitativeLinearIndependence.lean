/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import DifferentialGeometry.Analysis.Normed.FiniteSum
import Mathlib.Order.Interval.Set.Fin

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Quantitative linear independence and directional energy

A lower bound for the distance of each vector from the span of its predecessors
controls Gram--Schmidt normalization. This turns small images of a quantitatively
independent family into small Hilbert--Schmidt energy on its actual span.
-/
open Finset Set InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [FiniteDimensional ℝ E] in
private theorem norm_gramSchmidt_ge_infDist {k : ℕ} (v : Fin k → E) (i : Fin k) :
    Metric.infDist (v i) (Submodule.span ℝ (v '' Set.Iio i) : Set E) ≤
      ‖gramSchmidt ℝ v i‖ := by
  have hm : (∑ j ∈ Finset.Iio i, (ℝ ∙ gramSchmidt ℝ v j).starProjection (v i)) ∈
      Submodule.span ℝ (v '' Set.Iio i) := by
    rw [← span_gramSchmidt_Iio ℝ v i]
    apply Submodule.sum_mem
    intro j hj
    rw [Submodule.starProjection_singleton]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩
  rw [gramSchmidt_def]
  simpa only [dist_eq_norm] using (Metric.infDist_le_dist_of_mem (x := v i) hm)

omit [FiniteDimensional ℝ E] in
private theorem orthonormal_gramSchmidt_of_separation {k : ℕ} (v : Fin k → E)
    {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ i, τ ≤ Metric.infDist (v i) (Submodule.span ℝ (v '' Set.Iio i) : Set E)) :
    Orthonormal ℝ (gramSchmidtNormed ℝ v) := by
  have hg (i : Fin k) : gramSchmidt ℝ v i ≠ 0 :=
    norm_ne_zero_iff.mp (hτ.trans_le ((hsep i).trans (norm_gramSchmidt_ge_infDist v i))).ne'
  constructor
  · intro i
    change ‖(‖gramSchmidt ℝ v i‖⁻¹ : ℝ) • gramSchmidt ℝ v i‖ = 1
    exact norm_smul_inv_norm (hg i)
  · intro i j hij
    simp only [gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal ℝ v hij, mul_zero]

private theorem gramSchmidt_eq_sub_sum_normalized {k : ℕ} (v : Fin k → E)
    (hw : Orthonormal ℝ (gramSchmidtNormed ℝ v)) (i : Fin k) :
    gramSchmidt ℝ v i = v i - ∑ j ∈ Finset.Iio i,
      ⟪gramSchmidtNormed ℝ v j, v i⟫ • gramSchmidtNormed ℝ v j := by
  rw [gramSchmidt_def]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hs : ℝ ∙ gramSchmidtNormed ℝ v j = ℝ ∙ gramSchmidt ℝ v j := by
    simpa only [Set.image_singleton] using span_gramSchmidtNormed (𝕜 := ℝ) v {j}
  calc
    _ = (ℝ ∙ gramSchmidtNormed ℝ v j).starProjection (v i) :=
      (congrArg (fun L : Submodule ℝ E => L.starProjection (v i)) hs).symm
    _ = _ := Submodule.starProjection_unit_singleton ℝ (hw.norm_eq_one j) (v i)

private theorem normalized_direction_bound {k : ℕ} (v : Fin k → E)
    {τ M : ℝ} (hτ : 0 < τ) (hv : ∀ i, ‖v i‖ ≤ M)
    (hsep : ∀ i, τ ≤ Metric.infDist (v i) (Submodule.span ℝ (v '' Set.Iio i) : Set E))
    (A : E →L[ℝ] F) (i : Fin k) :
    ‖A (gramSchmidtNormed ℝ v i)‖ ^ 2 ≤ 2 / τ ^ 2 *
      (‖A (v i)‖ ^ 2 + (k : ℝ) * M ^ 2 *
        ∑ j ∈ Finset.Iio i, ‖A (gramSchmidtNormed ℝ v j)‖ ^ 2) := by
  let w := gramSchmidtNormed ℝ v
  have hw := orthonormal_gramSchmidt_of_separation v hτ hsep
  have hcoeff (j : Fin k) : |⟪w j, v i⟫| ≤ M := by
    have hj : ‖w j‖ = 1 := hw.norm_eq_one j
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [hj, one_mul] using hv i)
  have hsum : ‖∑ j ∈ Finset.Iio i, ⟪w j, v i⟫ • A (w j)‖ ^ 2 ≤
      (k : ℝ) * M ^ 2 * ∑ j ∈ Finset.Iio i, ‖A (w j)‖ ^ 2 := by
    have hs : (∑ j ∈ Finset.Iio i, ‖⟪w j, v i⟫ • A (w j)‖ ^ 2) ≤
        M ^ 2 * ∑ j ∈ Finset.Iio i, ‖A (w j)‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hcoeff j) 2) (sq_nonneg _)
    have hcard : ((Finset.Iio i).card : ℝ) ≤ k := by
      exact_mod_cast (show (Finset.Iio i).card ≤ k by simp)
    calc
      _ ≤ ((Finset.Iio i).card : ℝ) * ∑ j ∈ Finset.Iio i, ‖⟪w j, v i⟫ • A (w j)‖ ^ 2 :=
        Finset.norm_sum_sq_le_card_mul_sum_norm_sq _ _
      _ ≤ (k : ℝ) * (M ^ 2 * ∑ j ∈ Finset.Iio i, ‖A (w j)‖ ^ 2) :=
        mul_le_mul hcard hs (Finset.sum_nonneg fun j _ => sq_nonneg _) (Nat.cast_nonneg k)
      _ = _ := by ring
  have hg : ‖A (gramSchmidt ℝ v i)‖ ^ 2 ≤
      2 * (‖A (v i)‖ ^ 2 + (k : ℝ) * M ^ 2 * ∑ j ∈ Finset.Iio i, ‖A (w j)‖ ^ 2) := by
    rw [gramSchmidt_eq_sub_sum_normalized v hw i, map_sub, map_sum]
    simp only [map_smul]
    have htri := norm_sub_le (A (v i)) (∑ j ∈ Finset.Iio i, ⟪w j, v i⟫ • A (w j))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, hsum,
      sq_nonneg (‖A (v i)‖ - ‖∑ j ∈ Finset.Iio i, ⟪w j, v i⟫ • A (w j)‖)]
  have hnorm : τ ≤ ‖gramSchmidt ℝ v i‖ :=
    (hsep i).trans (norm_gramSchmidt_ge_infDist v i)
  have hgp : 0 < ‖gramSchmidt ℝ v i‖ := hτ.trans_le hnorm
  change ‖A ((‖gramSchmidt ℝ v i‖⁻¹ : ℝ) • gramSchmidt ℝ v i)‖ ^ 2 ≤ _
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    mul_pow, inv_pow]
  have hc : (‖gramSchmidt ℝ v i‖ ^ 2)⁻¹ ≤ (τ ^ 2)⁻¹ :=
    inv_le_inv₀ (sq_pos_of_pos hgp) (sq_pos_of_pos hτ) |>.mpr
      (pow_le_pow_left₀ hτ.le hnorm 2)
  calc
    _ ≤ (τ ^ 2)⁻¹ * (2 * (‖A (v i)‖ ^ 2 +
        (k : ℝ) * M ^ 2 * ∑ j ∈ Finset.Iio i, ‖A (w j)‖ ^ 2)) :=
      mul_le_mul hc hg (sq_nonneg _) (inv_nonneg.mpr (sq_nonneg _))
    _ = _ := by ring

private theorem sum_le_of_predecessor_bounds {k : ℕ} (α β : Fin k → ℝ)
    (hβ : ∀ i, 0 ≤ β i) {c D : ℝ} (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hstep : ∀ i, α i ≤ c * (β i + D * ∑ j ∈ Finset.Iio i, α j)) :
    ∑ i, α i ≤ (k : ℝ) * (1 + c * (D * k + 1)) ^ k * ∑ i, β i := by
  let B := 1 + c * (D * k + 1)
  let Q := ∑ i, β i
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => hβ i
  have hB : 1 ≤ B := by
    dsimp only [B]
    exact le_add_of_nonneg_right (mul_nonneg hc (add_nonneg
      (mul_nonneg hD (Nat.cast_nonneg k)) zero_le_one))
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hβQ (i : Fin k) : β i ≤ Q := Finset.single_le_sum (fun j _ => hβ j) (Finset.mem_univ i)
  have hi : ∀ i : Fin k, α i ≤ B ^ (i.val + 1) * Q := by
    intro i
    induction i using (wellFounded_lt (α := Fin k)).induction with
    | h i ih =>
      have hs : (∑ j ∈ Finset.Iio i, α j) ≤ (k : ℝ) * (B ^ i.val * Q) := by
        calc
          _ ≤ ∑ _j ∈ Finset.Iio i, B ^ i.val * Q := by
            apply Finset.sum_le_sum
            intro j hj
            have hji := Finset.mem_Iio.mp hj
            exact (ih j hji).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hB (by omega : j.val + 1 ≤ i.val)) hQ)
          _ = ((Finset.Iio i).card : ℝ) * (B ^ i.val * Q) := by simp
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (show (Finset.Iio i).card ≤ k by simp)) (by positivity)
      have hQB : Q ≤ B ^ i.val * Q := le_mul_of_one_le_left hQ (one_le_pow₀ hB)
      calc
        α i ≤ c * (β i + D * ∑ j ∈ Finset.Iio i, α j) := hstep i
        _ ≤ c * (B ^ i.val * Q + D * ((k : ℝ) * (B ^ i.val * Q))) :=
          mul_le_mul_of_nonneg_left (add_le_add ((hβQ i).trans hQB)
            (mul_le_mul_of_nonneg_left hs hD)) hc
        _ = (c * (D * k + 1)) * (B ^ i.val * Q) := by ring
        _ ≤ B * (B ^ i.val * Q) := mul_le_mul_of_nonneg_right
          (by dsimp only [B]; linarith) (by positivity)
        _ = B ^ (i.val + 1) * Q := by rw [pow_succ]; ring
  calc
    ∑ i, α i ≤ ∑ _i : Fin k, B ^ k * Q := by
      apply Finset.sum_le_sum
      intro i _
      exact (hi i).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hB (by omega : i.val + 1 ≤ k)) hQ)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

omit [FiniteDimensional ℝ E] in
/-- Quantitatively separated vectors span a space of the expected dimension. -/
theorem finrank_span_eq_of_separation {k : ℕ} (v : Fin k → E) {τ : ℝ} (hτ : 0 < τ)
    (hsep : ∀ i, τ ≤ Metric.infDist (v i) (Submodule.span ℝ (v '' Set.Iio i) : Set E)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = k := by
  have hw := orthonormal_gramSchmidt_of_separation v hτ hsep
  rw [← span_gramSchmidt ℝ v, ← span_gramSchmidtNormed_range v]
  simpa only [Fintype.card_fin] using finrank_span_eq_card hw.linearIndependent

/-- Small images of separated bounded vectors control directional energy on their actual span. -/
theorem ContinuousLinearMap.hilbertSchmidtInner_restrict_span_le_of_separation
    {k : ℕ} (v : Fin k → E) {τ M : ℝ} (hτ : 0 < τ) (hv : ∀ i, ‖v i‖ ≤ M)
    (hsep : ∀ i, τ ≤ Metric.infDist (v i) (Submodule.span ℝ (v '' Set.Iio i) : Set E))
    (A : E →L[ℝ] F) :
    (A.comp (Submodule.span ℝ (Set.range v)).subtypeL).hilbertSchmidtInner
      (A.comp (Submodule.span ℝ (Set.range v)).subtypeL) ≤
      (k : ℝ) * (1 + 2 / τ ^ 2 * ((k : ℝ) ^ 2 * M ^ 2 + 1)) ^ k * ∑ i, ‖A (v i)‖ ^ 2 := by
  let w := gramSchmidtNormed ℝ v
  have hw := orthonormal_gramSchmidt_of_separation v hτ hsep
  have hh := sum_le_of_predecessor_bounds (fun i => ‖A (w i)‖ ^ 2) (fun i => ‖A (v i)‖ ^ 2)
    (fun i => sq_nonneg _) (by positivity : 0 ≤ 2 / τ ^ 2)
    (by positivity : 0 ≤ (k : ℝ) * M ^ 2) (fun i => by
      simpa only [mul_assoc] using normalized_direction_bound v hτ hv hsep A i)
  have hbw : Orthonormal ℝ (Module.Basis.span hw.linearIndependent) := by
    convert orthonormal_span hw using 1
    funext i
    exact Subtype.ext (Module.Basis.coe_span_apply hw.linearIndependent i)
  let b := (Module.Basis.span hw.linearIndependent).toOrthonormalBasis hbw
  have hb (i : Fin k) : (b i : E) = w i := by
    simp only [b, Module.Basis.coe_toOrthonormalBasis, Module.Basis.span_apply, w]
  rw [← span_gramSchmidt ℝ v, ← span_gramSchmidtNormed_range v]
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum b]
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hb,
    real_inner_self_eq_norm_sq]
  convert hh using 1
  ring


end

open Metric
noncomputable section

section Greedy
variable {E : Type*}

private theorem snoc_image_predecessors {j : ℕ} (v : Fin j → E) (x : E)
    (i : Fin j) :
    Fin.snoc v x '' Set.Iio i.castSucc = v '' Set.Iio i := by
  rw [← Fin.image_castSucc_Iio, Set.image_image]
  congr 1
  funext h
  exact @Fin.snoc_castSucc j (fun _ => E) x v h

private theorem snoc_image_last_predecessors {j : ℕ} (v : Fin j → E) (x : E) :
    Fin.snoc v x '' Set.Iio (Fin.last j) = Set.range v := by
  have hi : Set.Iio (Fin.last j) = Set.range (Fin.castSucc : Fin j → Fin (j + 1)) := by
    ext i
    simp only [Set.mem_Iio, Fin.lt_def, Fin.val_last,
      Fin.range_castSucc, Set.mem_ofPred_eq]
  rw [hi, ← Set.range_comp]
  congr 1
  funext i
  exact @Fin.snoc_castSucc j (fun _ => E) x v i

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem separation_snoc {j : ℕ} (v : Fin j → E) (x : E) {τ : ℝ}
    (hv : ∀ i, τ ≤ infDist (v i) (Submodule.span ℝ (v '' Set.Iio i) : Set E))
    (hx : τ ≤ infDist x (Submodule.span ℝ (Set.range v) : Set E)) :
    ∀ i, τ ≤ infDist ((Fin.snoc v x : Fin (j + 1) → E) i)
      (Submodule.span ℝ (Fin.snoc v x '' Set.Iio i) : Set E) := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Fin.snoc_last, snoc_image_last_predecessors] using hx
  | cast i => simpa only [Fin.snoc_castSucc, snoc_image_predecessors] using hv i

/-- A set lies in a strict tube about a finite-dimensional space of rank less
than `k`, or contains `k` points separated from successive spans by at least the
tube radius. -/
theorem Submodule.exists_low_rank_tube_or_separated_vectors (S : Set E)
    {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    (∃ L : Submodule ℝ E, FiniteDimensional ℝ L ∧ Module.finrank ℝ L < k ∧
      ∀ x ∈ S, infDist x (L : Set E) < τ) ∨
    ∃ v : Fin k → E, (∀ i, v i ∈ S) ∧
      ∀ i, τ ≤ infDist (v i) (Submodule.span ℝ (v '' Set.Iio i) : Set E) := by
  classical
  induction k with
  | zero =>
      right
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
      rcases ih with ⟨L, hfinite, hL, hnear⟩ | ⟨v, hv, hsep⟩
      · exact Or.inl ⟨L, hfinite, hL.trans (Nat.lt_succ_self k), hnear⟩
      · by_cases hnear : ∀ x ∈ S,
            infDist x (Submodule.span ℝ (Set.range v) : Set E) < τ
        · left
          refine ⟨Submodule.span ℝ (Set.range v),
            FiniteDimensional.span_of_finite ℝ (Set.finite_range v), ?_, hnear⟩
          rw [finrank_span_eq_of_separation v hτ hsep]
          exact Nat.lt_succ_self k
        · push Not at hnear
          obtain ⟨x, hx, hfar⟩ := hnear
          right
          refine ⟨Fin.snoc v x, ?_, separation_snoc v x hsep hfar⟩
          intro i
          induction i using Fin.lastCases with
          | last => simpa only [Fin.snoc_last] using hx
          | cast i => simpa only [Fin.snoc_castSucc] using hv i

end Greedy
end

/-! Perturbed separated frames: construct interpolation and prove it
surjective before estimating the operator on the whole target subspace.
Perturbation changes conditioning, without an additive final error. -/

open Set Metric
open scoped NNReal ENNReal

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem norm_apply_le_of_separated_vector_bounds
    {k : ℕ} (v : Fin k → E) {τ M ε : ℝ} (hτ : 0 < τ)
    (hv : ∀ i, ‖v i‖ ≤ M)
    (hsep : ∀ i, τ ≤ infDist (v i)
      (Submodule.span ℝ (v '' Set.Iio i) : Set E))
    (A : E →L[ℝ] F) (hε : 0 ≤ ε) (hA : ∀ i, ‖A (v i)‖ ≤ ε)
    {x : E} (hx : x ∈ Submodule.span ℝ (range v)) :
    ‖A x‖ ≤ Real.sqrt ((k : ℝ) ^ 2 *
      (1 + 2 / τ ^ 2 * ((k : ℝ) ^ 2 * M ^ 2 + 1)) ^ k) * ε * ‖x‖ := by
  let W := Submodule.span ℝ (range v)
  let B : ℝ := 1 + 2 / τ ^ 2 * ((k : ℝ) ^ 2 * M ^ 2 + 1)
  let D : ℝ := (k : ℝ) ^ 2 * B ^ k
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hsum : (∑ i, ‖A (v i)‖ ^ 2) ≤ (k : ℝ) * ε ^ 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
        pow_le_pow_left₀ (norm_nonneg _) (hA i) 2)
  have hHS : (A.comp W.subtypeL).hilbertSchmidtInner (A.comp W.subtypeL) ≤
      D * ε ^ 2 := by
    calc
      _ ≤ ((k : ℝ) * B ^ k) * ∑ i, ‖A (v i)‖ ^ 2 :=
        A.hilbertSchmidtInner_restrict_span_le_of_separation v hτ hv hsep
      _ ≤ ((k : ℝ) * B ^ k) * ((k : ℝ) * ε ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by dsimp only [D]; ring
  have hh := (A.comp W.subtypeL).norm_apply_sq_le_hilbertSchmidtInner_mul ⟨x, hx⟩
  change ‖A x‖ ^ 2 ≤
    (A.comp W.subtypeL).hilbertSchmidtInner (A.comp W.subtypeL) * ‖x‖ ^ 2 at hh
  change ‖A x‖ ≤ Real.sqrt D * ε * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (hh.trans (mul_le_mul_of_nonneg_right hHS (sq_nonneg _))).trans_eq
  simp only [mul_pow, Real.sq_sqrt hD]

/-- Small images of a perturbed separated frame control the operator on the
whole equal-dimensional subspace. The supplied vectors, their proximity, and
their operator images are the inputs; no span equality or desired operator
bound is assumed. Rank zero is included. -/
theorem ContinuousLinearMap.norm_apply_le_of_perturbed_separated_frame
    (A : E →L[ℝ] F) (P : Submodule ℝ E) {k : ℕ}
    (hdim : Module.finrank ℝ P = k) (v : Fin k → E)
    {τ M η ε : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hv : ∀ i, ‖v i‖ ≤ M)
    (hsep : ∀ i, τ ≤ infDist (v i)
      (Submodule.span ℝ (v '' Set.Iio i) : Set E))
    (p : Fin k → P) (hp : ∀ i, ‖(p i : E) - v i‖ ≤ η)
    (hAp : ∀ i, ‖A (p i : E)‖ ≤ ε) :
    let κ : ℝ := Real.sqrt ((k : ℝ) ^ 2 *
      (1 + 2 / τ ^ 2 * ((k : ℝ) ^ 2 * M ^ 2 + 1)) ^ k)
    κ * η ≤ 1 / 2 → ∀ x : P, ‖A (x : E)‖ ≤ 2 * κ * ε * ‖x‖ := by
  classical
  let κ : ℝ := Real.sqrt ((k : ℝ) ^ 2 *
    (1 + 2 / τ ^ 2 * ((k : ℝ) ^ 2 * M ^ 2 + 1)) ^ k)
  change κ * η ≤ 1 / 2 → ∀ x : P, ‖A (x : E)‖ ≤ 2 * κ * ε * ‖x‖
  intro hsmall
  have hκ : 0 ≤ κ := Real.sqrt_nonneg _
  let W := Submodule.span ℝ (range v)
  have hW : Module.finrank ℝ W = k := finrank_span_eq_of_separation v hτ hsep
  have hvlin : LinearIndependent ℝ v := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    simpa only [Fintype.card_fin, Set.finrank, W] using hW.symm
  let b : Module.Basis (Fin k) ℝ W := Module.Basis.span hvlin
  let T : W →L[ℝ] P := (b.constr ℝ p).toContinuousLinearMap
  have hTv (i : Fin k) :
      T ⟨v i, Submodule.subset_span (mem_range_self i)⟩ = p i := by
    change (b.constr ℝ p) ⟨v i, Submodule.subset_span (mem_range_self i)⟩ = p i
    have hbi : b i = ⟨v i, Submodule.subset_span (mem_range_self i)⟩ := by
      apply Subtype.ext
      exact Module.Basis.coe_span_apply hvlin i
    rw [← hbi]
    exact b.constr_basis ℝ p i
  let D : E →L[ℝ] E :=
    (P.subtypeL.comp T - W.subtypeL).comp W.orthogonalProjectionOnto
  have hDu (u : W) : D (u : E) = (T u : E) - (u : E) := by
    simp only [D, ContinuousLinearMap.comp_apply, sub_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, Submodule.subtypeL_apply]
  have hDv (i : Fin k) : D (v i) = (p i : E) - v i := by
    simpa only [hTv] using hDu ⟨v i, Submodule.subset_span (mem_range_self i)⟩
  have hDsmall (u : W) : ‖(T u : E) - (u : E)‖ ≤ κ * η * ‖u‖ := by
    have hh := norm_apply_le_of_separated_vector_bounds v hτ hv hsep D hη
      (fun i => by rw [hDv]; exact hp i) u.property
    simpa only [hDu, Submodule.norm_coe] using hh
  have hlower (u : W) : ‖u‖ ≤ 2 * ‖T u‖ := by
    have hh := hDsmall u
    have hc := mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)
    have hn := norm_sub_norm_le (u : E) (T u : E)
    rw [norm_sub_rev] at hn
    change ‖u‖ - ‖T u‖ ≤ ‖(T u : E) - (u : E)‖ at hn
    nlinarith only [hh, hc, hn]
  have hinj : Function.Injective T := by
    intro u w huw
    have hz : T (u - w) = 0 := by rw [map_sub, huw, sub_self]
    have hh := hlower (u - w)
    rw [hz, norm_zero, mul_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hW.trans hdim.symm) (f := T.toLinearMap)).mp hinj
  let B : E →L[ℝ] F := A.comp ((P.subtypeL.comp T).comp W.orthogonalProjectionOnto)
  have hBu (u : W) : B (u : E) = A (T u : E) := by
    simp only [B, ContinuousLinearMap.comp_apply,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, Submodule.subtypeL_apply]
  have hBv (i : Fin k) : B (v i) = A (p i : E) := by
    simpa only [hTv] using hBu ⟨v i, Submodule.subset_span (mem_range_self i)⟩
  have hBsmall (u : W) : ‖A (T u : E)‖ ≤ κ * ε * ‖u‖ := by
    have hh := norm_apply_le_of_separated_vector_bounds v hτ hv hsep B hε
      (fun i => by rw [hBv]; exact hAp i) u.property
    simpa only [hBu, Submodule.norm_coe] using hh
  intro x
  obtain ⟨u, hu⟩ := hsurj x
  have hh := hBsmall u
  have hn := hlower u
  rw [hu] at hh hn
  calc
    ‖A (x : E)‖ ≤ κ * ε * ‖u‖ := hh
    _ ≤ κ * ε * (2 * ‖x‖) :=
      mul_le_mul_of_nonneg_left hn (mul_nonneg hκ hε)
    _ = 2 * κ * ε * ‖x‖ := by ring

end
