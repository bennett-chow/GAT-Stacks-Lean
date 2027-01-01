/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.OrthogonalApproximation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Orthogonal alignment of averaged orthonormal fields.
The fields may take values in different inner product fibers. The actual
cross-Gram matrix determines the chosen orthogonal matrix; its row-Gram
defect controls the integrated error. An explicit tolerance makes the
energy budget uniform over the base space and measure. -/

noncomputable section
open Finset MeasureTheory Matrix
open scoped BigOperators Matrix.Norms.Operator
namespace InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

/-- The exact projection-error identity for averaged orthonormal fields,
including fields with different fibers at different points. -/
theorem integral_norm_row_sub_sq_eq {k : ℕ}
    (u : ∀ x, V x) (v : Fin k → ∀ x, V x) (c : Fin k → ℝ)
    (hu : Integrable (fun x => inner ℝ (u x) (u x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ j, Integrable (fun x => inner ℝ (u x) (v j x)) μ)
    (huunit : (∫ x, inner ℝ (u x) (u x) ∂μ) = 1)
    (hvorth : ∀ i j, (∫ x, inner ℝ (v i x) (v j x) ∂μ) = if i = j then 1 else 0) :
    (∫ x, ‖(∑ j, c j • v j x) - u x‖ ^ 2 ∂μ) =
      (∑ j, (c j - ∫ x, inner ℝ (u x) (v j x) ∂μ) ^ 2) + 1 -
        ∑ j, (∫ x, inner ℝ (u x) (v j x) ∂μ) ^ 2 := by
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
  rw [integral_add hdiff hu,
    integral_sub hquad (hlinear.const_mul 2), integral_const_mul, huunit]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => ((hv i j).const_mul (c j)).const_mul (c i))),
    integral_finsetSum _ (fun j _ => (huv j).const_mul (c j))]
  simp_rw [integral_finsetSum _ (fun j _ => ((hv _ j).const_mul (c j)).const_mul (c _)),
    integral_const_mul, hvorth]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  ring_nf

end InnerProductSpace

namespace InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {V : X → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]

/-- An actual orthogonal matrix aligns averaged orthonormal fields whenever
their cross-Gram matrix has small row-Gram defect. The geometric step proving
that defect from a nonsymmetry hypothesis is separate. -/
theorem exists_orthogonal_averaged_frame_alignment {k : ℕ}
    (u v : Fin k → ∀ x, V x)
    (hu : ∀ i, Integrable (fun x => inner ℝ (u i x) (u i x)) μ)
    (hv : ∀ i j, Integrable (fun x => inner ℝ (v i x) (v j x)) μ)
    (huv : ∀ i j, Integrable (fun x => inner ℝ (u i x) (v j x)) μ)
    (huunit : ∀ i, (∫ x, inner ℝ (u i x) (u i x) ∂μ) = 1)
    (hvorth : ∀ i j, (∫ x, inner ℝ (v i x) (v j x) ∂μ) = if i = j then 1 else 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : (k : ℝ) * ε ≤ 1 / 2) :
    let A : Matrix (Fin k) (Fin k) ℝ := fun i j => ∫ x, inner ℝ (u i x) (v j x) ∂μ
    (∀ i j, |(A * Aᵀ) i j - if i = j then 1 else 0| ≤ ε) →
    ∃ O : Matrix (Fin k) (Fin k) ℝ, O ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
      (∑ i, ∫ x, ‖(∑ j, O i j • v j x) - u i x‖ ^ 2 ∂μ) ≤
        (k : ℝ) * ε + (k : ℝ) ^ 2 *
          ((4 * (k : ℝ) ^ 3 *
            (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) * ε) ^ 2 := by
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
      (k : ℝ) * (C * ε) ^ 2 + ε := by
    rw [integral_norm_row_sub_sq_eq (u i) v (O i) (hu i) hv (huv i) (huunit i) hvorth]
    have hsum : (∑ j, (O i j - A i j) ^ 2) ≤ (k : ℝ) * (C * ε) ^ 2 := by
      simpa using sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin k))) => hentry i j)
    have hdefect := (abs_le.mp (hcross i i)).1
    change -ε ≤ (A * Aᵀ) i i - (if i = i then 1 else 0) at hdefect
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ite_true, ← pow_two] at hdefect
    change (∑ j, (O i j - A i j) ^ 2) + 1 - ∑ j, (A i j) ^ 2 ≤ _
    linarith
  calc
    _ ≤ ∑ _i : Fin k, ((k : ℝ) * (C * ε) ^ 2 + ε) := sum_le_sum (fun i _ => hrow i)
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [C]; ring_nf
end InnerProductSpace

namespace InnerProductSpace

/-- An explicit rank-dependent cross-Gram tolerance for a prescribed
positive frame-energy budget. It is independent of the base geometry. -/
def orthogonalFrameTolerance (k : ℕ) (B : ℝ) : ℝ :=
  min (1 / (2 * ((k : ℝ) + 1)))
    (B / (2 * ((k : ℝ) + 1) ^ 2 *
      (4 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k) + 1) ^ 2))

/-- The explicit tolerance is positive, permits orthogonalization, and
makes the resulting actual energy no larger than the prescribed budget. -/
theorem orthogonalFrameTolerance_spec (k : ℕ) {B : ℝ} (hB : 0 < B) :
    let ε := orthogonalFrameTolerance k B
    0 < ε ∧ (k : ℝ) * ε ≤ 1 / 2 ∧
      (k : ℝ) * ε + (k : ℝ) ^ 2 *
        ((4 * (k : ℝ) ^ 3 *
          (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)) * ε) ^ 2 ≤ B := by
  let C : ℝ := 4 * (k : ℝ) ^ 3 * (1 + (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2) ^ k)
  let Q := ((k : ℝ) + 1) ^ 2 * (C + 1) ^ 2
  let ε := orthogonalFrameTolerance k B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hε : 0 < ε := by dsimp [ε, orthogonalFrameTolerance]; positivity
  have hfirst : ε ≤ 1 / (2 * ((k : ℝ) + 1)) := min_le_left _ _
  have hbudget : ε ≤ B / (2 * Q) := by
    have h : ε ≤ B / (2 * ((k : ℝ) + 1) ^ 2 * (C + 1) ^ 2) := min_le_right _ _
    simpa only [Q, mul_assoc] using h
  have hεone : ε ≤ 1 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * ((k : ℝ) + 1))).mp hfirst
    nlinarith [mul_nonneg hk hε.le]
  have hsmall : (k : ℝ) * ε ≤ 1 / 2 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * ((k : ℝ) + 1))).mp hfirst
    nlinarith
  have hkQ : (k : ℝ) ≤ Q := by
    have hk' : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    have hC' : (1 : ℝ) ≤ (C + 1) ^ 2 := by nlinarith [sq_nonneg C]
    exact hk'.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hC' (sq_nonneg ((k : ℝ) + 1)))
  have hkkC : (k : ℝ) ^ 2 * C ^ 2 ≤ Q := by
    apply mul_le_mul
    · nlinarith
    · nlinarith
    · positivity
    · positivity
  have hpow : ε ^ 2 ≤ ε := by nlinarith
  refine ⟨hε, hsmall, ?_⟩
  change (k : ℝ) * ε + (k : ℝ) ^ 2 * (C * ε) ^ 2 ≤ B
  have hpow' := mul_le_mul_of_nonneg_left hpow
    (mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg C))
  have hc := mul_le_mul_of_nonneg_right (add_le_add hkQ hkkC) hε.le
  have hb := (le_div_iff₀ (by positivity : 0 < 2 * Q)).mp hbudget
  nlinarith only [hpow', hc, hb]
end InnerProductSpace
