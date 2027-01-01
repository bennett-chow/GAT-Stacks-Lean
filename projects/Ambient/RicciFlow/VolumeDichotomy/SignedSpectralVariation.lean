/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPrincipalMatrix

/-! # Variation of the ordered horizontal spectrum across all eigenvalue multiplicities -/
noncomputable section
open Matrix
open scoped BigOperators
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private theorem signed_orthogonal_row_sq (U : Mat) (hu : U * Uᵀ = 1) (i : Fin 3) :
    ∑ j, U i j ^ 2 = 1 := by
  have h := congrFun (congrFun hu i) i
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,pow_two] using h

private theorem signed_conjugate_diagonal_error
    (A B U : Mat) (hU : U * Uᵀ = 1) {e : ℝ} (he : 0 ≤ e)
    (hab : ∀ i j, |A i j - B i j| ≤ e) (i : Fin 3) :
    |(U * A * Uᵀ) i i - (U * B * Uᵀ) i i| ≤ 9 * e := by
  have hrow (j : Fin 3) : |U i j| ≤ 1 := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => sq_nonneg (U i k))
      (Finset.mem_univ j)
    rw [signed_orthogonal_row_sq U hU i] at h
    exact abs_le.mpr ⟨by nlinarith only [h,sq_nonneg (U i j+1)],
      by nlinarith only [h,sq_nonneg (U i j-1)]⟩
  have hsum : (U * A * Uᵀ) i i - (U * B * Uᵀ) i i =
      ∑ k, ∑ j, U i j * (A j k-B j k) * U i k := by
    simp [Matrix.mul_apply,Fin.sum_univ_three]
    ring
  rw [hsum]
  calc
    _ ≤ ∑ k, |∑ j, U i j * (A j k-B j k) * U i k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 3, ∑ _j : Fin 3, e := by
      apply Finset.sum_le_sum
      intro k _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul,abs_mul]
      have hj := mul_le_mul (hrow j) (hab j k) (abs_nonneg _) zero_le_one
      simpa only [one_mul,mul_one] using
        mul_le_mul hj (hrow k) (abs_nonneg _) (by simpa only [one_mul] using he)
    _ = 9 * e := by simp; ring

private theorem signed_conjugate_diagonal_between (B U V : Mat) (ν : Fin 3 → ℝ)
    (hU : U * Uᵀ = 1) (hV : Vᵀ * V = 1) (hd : V * B * Vᵀ = Matrix.diagonal ν)
    (h₁ : ν 1 ≤ ν 2) (h₂ : ν 2 ≤ ν 0) (i : Fin 3) :
    (U * B * Uᵀ) i i ∈ Set.Icc (ν 1) (ν 0) := by
  let W := U * Vᵀ
  have hW : W * Wᵀ = 1 := by
    change (U * Vᵀ) * (U * Vᵀ)ᵀ = 1
    rw [Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _ = U * (Vᵀ * V) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV,Matrix.mul_one,hU]
  have hcon : W * Matrix.diagonal ν*Wᵀ = U * B * Uᵀ := by
    dsimp only [W]
    rw [← hd,Matrix.transpose_mul,Matrix.transpose_transpose]
    calc
      _ = U * (Vᵀ * V) * B * (Vᵀ * V) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV,Matrix.mul_one,Matrix.mul_one]
  have hh : (U * B * Uᵀ) i i = ∑ j, ν j * (W i j)^2 := by
    rw [← hcon]
    simp [Matrix.mul_apply,Fin.sum_univ_three]
    ring
  rw [hh]
  have hunit := signed_orthogonal_row_sq W hW i
  have hlow (j : Fin 3) : ν 1 ≤ ν j := by
    fin_cases j <;> first | exact h₁.trans h₂ | exact h₁ | rfl
  have hhigh (j : Fin 3) : ν j ≤ ν 0 := by
    fin_cases j <;> first | exact h₁.trans h₂ | exact h₂ | rfl
  constructor
  · calc
      _ = ∑ j, ν 1 * (W i j)^2 := by rw [← Finset.mul_sum,hunit,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hlow j) (sq_nonneg _)
  · calc
      _ ≤ ∑ j, ν 0 * (W i j)^2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hhigh j) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum,hunit,mul_one]

/-- Pointwise perturbation in a common orthonormal gauge controls both extremal actual
eigenvalues. The estimates are uniform through a collision of two or three eigenvalues. -/
theorem ordered_horizontal_extrema_variation (A B U V : Mat) (μ ν : Fin 3 → ℝ)
    (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1)
    (hm : U * A * Uᵀ = Matrix.diagonal μ) (hn : V * B * Vᵀ = Matrix.diagonal ν)
    (hm₁ : μ 1 ≤ μ 2) (hm₂ : μ 2 ≤ μ 0) (hn₁ : ν 1 ≤ ν 2) (hn₂ : ν 2 ≤ ν 0)
    {e : ℝ} (he : 0 ≤ e) (hab : ∀ i j, |A i j - B i j| ≤ e) :
    |μ 0 - ν 0| ≤ 9 * e ∧ |μ 1 - ν 1| ≤ 9 * e := by
  have hba (i j) : |B i j-A i j| ≤ e := by rw [abs_sub_comm]; exact hab i j
  have htop (i : Fin 3) := signed_conjugate_diagonal_between B U V ν hU
    (mul_eq_one_comm.mp hV) hn hn₁ hn₂ i
  have hbot (i : Fin 3) := signed_conjugate_diagonal_between A V U μ hV
    (mul_eq_one_comm.mp hU) hm hm₁ hm₂ i
  have hu (i : Fin 3) := signed_conjugate_diagonal_error A B U hU he hab i
  have hv (i : Fin 3) := signed_conjugate_diagonal_error B A V hV he hba i
  simp only [hm,Matrix.diagonal_apply_eq] at hu
  simp only [hn,Matrix.diagonal_apply_eq] at hv
  constructor
  · exact abs_le.mpr ⟨by linarith only [(abs_le.mp (hv 0)).2,(hbot 0).2],
      by linarith only [(abs_le.mp (hu 0)).2,(htop 0).2]⟩
  · exact abs_le.mpr ⟨by linarith only [(abs_le.mp (hu 1)).1,(htop 1).1],
      by linarith only [(abs_le.mp (hv 1)).1,(hbot 1).1]⟩

end RicciFlow.VolumeDichotomy
