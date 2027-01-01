/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.InnerProductSpace.FrameAlignment

/-! Orthogonal alignment with explicit errors in mean normalization.
The pointwise fields and their actual cross-Gram matrix are retained.
The two mean-Gram losses contribute k times the diagonal error and k cubed
times the full Gram error. No change of the original fields is needed. -/

noncomputable section
open Finset MeasureTheory Matrix
open scoped Matrix.Norms.Operator
namespace InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

/-- The actual energy expansion without mean normalization assumptions. -/
theorem integral_norm_row_sub_sq_eq_mean {k : ℕ}
    (u : ∀ x, V x) (v : Fin k → ∀ x, V x) (c : Fin k → ℝ)
    (hu : Integrable (fun x => inner ℝ (u x) (u x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ j, Integrable (fun x => inner ℝ (u x) (v j x)) μ) :
    (∫ x, ‖(∑ j, c j • v j x) - u x‖ ^ 2 ∂μ) =
      (∑ i, ∑ j, c i * (c j * ∫ x, inner ℝ (v i x) (v j x) ∂μ)) -
        2 * (∑ j, c j * ∫ x, inner ℝ (u x) (v j x) ∂μ) +
          ∫ x, inner ℝ (u x) (u x) ∂μ := by
  have heq (x : X) : ‖(∑ j, c j • v j x) - u x‖ ^ 2 =
      (∑ i, ∑ j, c i * (c j * inner ℝ (v i x) (v j x))) -
        2 * (∑ j, c j * inner ℝ (u x) (v j x)) + inner ℝ (u x) (u x) := by
    rw [norm_sub_sq_real, real_inner_comm (u x) (∑ j, c j • v j x)]
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, mul_sum]
    congr 2
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [real_inner_comm (v i x) (v j x)]
  have hquad : Integrable (fun x => ∑ i, ∑ j,
      c i * (c j * inner ℝ (v i x) (v j x))) μ :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => ((hv i j).const_mul (c j)).const_mul (c i)))
  have hlinear : Integrable (fun x => ∑ j, c j * inner ℝ (u x) (v j x)) μ :=
    integrable_finsetSum _ (fun j _ => (huv j).const_mul (c j))
  have hdiff : Integrable (fun x => (∑ i, ∑ j, c i * (c j * inner ℝ (v i x) (v j x))) -
      2 * (∑ j, c j * inner ℝ (u x) (v j x))) μ := hquad.sub (hlinear.const_mul 2)
  simp_rw [heq]
  rw [integral_add hdiff hu, integral_sub hquad (hlinear.const_mul 2), integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => ((hv i j).const_mul (c j)).const_mul (c i))),
    integral_finsetSum _ (fun j _ => (huv j).const_mul (c j))]
  simp_rw [integral_finsetSum _ (fun j _ => ((hv _ j).const_mul (c j)).const_mul (c _)),
    integral_const_mul]

/-- A unit coefficient row has controlled energy error when the original
mean diagonal and Gram matrix are approximately normalized. -/
theorem integral_norm_row_sub_sq_le_of_mean_gram_error {k : ℕ}
    (u : ∀ x, V x) (v : Fin k → ∀ x, V x) (c : Fin k → ℝ)
    (hu : Integrable (fun x => inner ℝ (u x) (u x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ j, Integrable (fun x => inner ℝ (u x) (v j x)) μ)
    (hc : ∑ j, (c j) ^ 2 = 1) {γu γv : ℝ}
    (hU : (∫ x, inner ℝ (u x) (u x) ∂μ) ≤ 1 + γu)
    (hV : ∀ i j, |(∫ x, inner ℝ (v i x) (v j x) ∂μ) - if i = j then 1 else 0| ≤ γv) :
    (∫ x, ‖(∑ j, c j • v j x) - u x‖ ^ 2 ∂μ) ≤
      (∑ j, (c j - ∫ x, inner ℝ (u x) (v j x) ∂μ) ^ 2) + 1 -
        ∑ j, (∫ x, inner ℝ (u x) (v j x) ∂μ) ^ 2 + γu + (k : ℝ) ^ 2 * γv := by
  let A := fun j => ∫ x, inner ℝ (u x) (v j x) ∂μ
  let G := fun i j => ∫ x, inner ℝ (v i x) (v j x) ∂μ
  have hcb (j : Fin k) : |c j| ≤ 1 := by
    have hh := single_le_sum (fun b (_ : b ∈ (univ : Finset (Fin k))) => sq_nonneg (c b))
      (mem_univ j)
    rw [hc] at hh
    nlinarith [sq_abs (c j), abs_nonneg (c j)]
  have hcorr : (∑ i, ∑ j, c i * (c j * (G i j - if i = j then 1 else 0))) ≤
      (k : ℝ) ^ 2 * γv := by
    have ht (i j : Fin k) : c i * (c j * (G i j - if i = j then 1 else 0)) ≤ γv := by
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul]
      have hh := mul_le_mul (hcb i)
        (mul_le_mul (hcb j) (hV i j) (abs_nonneg _) zero_le_one)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
      simpa only [one_mul] using hh
    have hh := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin k))) =>
      sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin k))) => ht i j))
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, mul_assoc] using hh
  have hdiag : (∑ i, ∑ j, c i * (c j * (if i = j then (1 : ℝ) else 0))) = 1 := by
    simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, ← pow_two] using hc
  have hquad : (∑ i, ∑ j, c i * (c j * G i j)) ≤ 1 + (k : ℝ) ^ 2 * γv := by
    simp only [mul_sub, sum_sub_distrib] at hcorr
    rw [hdiag] at hcorr
    linarith
  rw [integral_norm_row_sub_sq_eq_mean u v c hu hv huv]
  change (∑ i, ∑ j, c i * (c j * G i j)) - 2 * (∑ j, c j * A j) + _ ≤
    (∑ j, (c j - A j) ^ 2) + 1 - ∑ j, (A j) ^ 2 + γu + (k : ℝ) ^ 2 * γv
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [hc]
  simp only [← mul_sum] at hquad
  linarith

/-- Mean-Gram errors are retained explicitly when choosing an orthogonal
alignment of the original fields. No preliminary renormalization is used. -/
theorem exists_orthogonal_averaged_frame_alignment_of_gram_error {k : ℕ}
    (u v : Fin k → ∀ x, V x)
    (hu : ∀ i, Integrable (fun x => inner ℝ (u i x) (u i x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ i j, Integrable (fun x => inner ℝ (u i x) (v j x)) μ)
    {γu γv : ℝ}
    (hU : ∀ i, (∫ x, inner ℝ (u i x) (u i x) ∂μ) ≤ 1 + γu)
    (hV : ∀ i j, |(∫ x, inner ℝ (v i x) (v j x) ∂μ) - if i = j then 1 else 0| ≤ γv)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : (k : ℝ) * ε ≤ 1 / 2) :
    let A : Matrix (Fin k) (Fin k) ℝ := fun i j => ∫ x, inner ℝ (u i x) (v j x) ∂μ
    (∀ i j, |(A * Aᵀ) i j - if i = j then 1 else 0| ≤ ε) →
    ∃ O : Matrix (Fin k) (Fin k) ℝ, O ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
      (∑ i, ∫ x, ‖(∑ j, O i j • v j x) - u i x‖ ^ 2 ∂μ) ≤
        (k : ℝ) * ε + (k : ℝ) ^ 2 *
          ((4 * (k : ℝ) ^ 3 *
            (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) * ε) ^ 2 +
          (k : ℝ) * γu + (k : ℝ) ^ 3 * γv := by
  dsimp only
  intro hcross
  let A : Matrix (Fin k) (Fin k) ℝ := fun i j => ∫ x, inner ℝ (u i x) (v j x) ∂μ
  let C : ℝ := 4 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)
  obtain ⟨O, hO, hclose⟩ := Matrix.exists_orthogonal_close_of_row_gram_close A hε hsmall hcross
  refine ⟨O, hO, ?_⟩
  have hC : 0 ≤ C * ε := by dsimp only [C]; positivity
  have hentry (i j : Fin k) : (O i j - A i j) ^ 2 ≤ (C * ε) ^ 2 := by
    have hb := (Matrix.abs_apply_le_linfty_opNorm (O - A) i j).trans hclose
    have hs := (sq_le_sq₀ (abs_nonneg _) hC).mpr hb
    simpa only [Matrix.sub_apply, sq_abs] using hs
  have hrow (i : Fin k) : (∫ x, ‖(∑ j, O i j • v j x) - u i x‖ ^ 2 ∂μ) ≤
      (k : ℝ) * (C * ε) ^ 2 + ε + γu + (k : ℝ) ^ 2 * γv := by
    have hOunit : ∑ j, (O i j) ^ 2 = 1 := by
      have hh := congrArg (fun T : Matrix (Fin k) (Fin k) ℝ => T i i)
        ((Matrix.mem_orthogonalGroup_iff _ _).mp hO)
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        ite_true, ← pow_two] using hh
    apply (integral_norm_row_sub_sq_le_of_mean_gram_error
      (u i) v (O i) (hu i) hv (huv i) hOunit (hU i) hV).trans
    have hsum : (∑ j, (O i j - A i j) ^ 2) ≤ (k : ℝ) * (C * ε) ^ 2 := by
      simpa using sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin k))) => hentry i j)
    have hdefect := (abs_le.mp (hcross i i)).1
    change -ε ≤ (A * Aᵀ) i i - (if i = i then 1 else 0) at hdefect
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ite_true, ← pow_two] at hdefect
    change (∑ j, (O i j - A i j) ^ 2) + 1 - ∑ j, (A i j) ^ 2 + γu +
      (k : ℝ) ^ 2 * γv ≤ _
    linarith
  calc
    _ ≤ ∑ _i : Fin k, ((k : ℝ) * (C * ε) ^ 2 + ε + γu + (k : ℝ) ^ 2 * γv) :=
      sum_le_sum (fun i _ => hrow i)
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [C]
      ring_nf

end InnerProductSpace
