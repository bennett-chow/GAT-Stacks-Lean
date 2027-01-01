/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.GramBounds
import Mathlib.Analysis.Matrix.Normed

/-! Quantitative triangular normalization near the identity. -/
noncomputable section
open Matrix Finset
namespace Matrix
variable {n : ℕ}

private theorem lower_triangular_mul_diagonal
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hB h, mul_zero]
    · rw [hA h, zero_mul]
  · simp

private theorem abs_entry_le_two_of_row_sq_le_two
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i, ∑ j, A i j ^ 2 ≤ 2)
    (i j : Fin n) : |A i j| ≤ 2 := by
  have hh : A i j ^ 2 ≤ ∑ k, A i k ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
  have h := hA i
  nlinarith [sq_abs (A i j), abs_nonneg (A i j)]

private theorem inverse_factor_bounds
    {A G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hAt : A.IsLowerTriangular) (hAp : ∀ i, 0 < A i i)
    (hε : 0 ≤ ε) (hsmall : (n : ℝ) * ε ≤ 1 / 2)
    (hG : ∀ i j, |G i j - if i = j then 1 else 0| ≤ ε)
    (hA : A * G * A.transpose = 1) :
    let L := A⁻¹
    L.IsLowerTriangular ∧ L * L.transpose = G ∧
      (∀ i j, |A i j| ≤ 2) ∧ (∀ i j, |L i j| ≤ 2) ∧
      (∀ i, 1 / 2 ≤ L i i) := by
  have hdet : 0 < A.det := by
    rw [Matrix.det_of_isLowerTriangular A hAt]
    exact prod_pos fun i _ => hAp i
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet.ne')
  let L := A⁻¹
  have hLt : L.IsLowerTriangular := blockTriangular_inv_of_blockTriangular hAt
  have hAL : A * L = 1 := mul_inv_of_invertible A
  have hLA : L * A = 1 := inv_mul_of_invertible A
  have hLL : L * L.transpose = G := by
    calc
      L * L.transpose = L * (A * G * A.transpose) * L.transpose := by rw [hA, mul_one]
      _ = (L * A) * G * (L * A).transpose := by
        simp only [Matrix.transpose_mul, mul_assoc]
      _ = G := by rw [hLA, one_mul, transpose_one, mul_one]
  have hrow (i : Fin n) : ∑ j, A i j ^ 2 ≤ 2 := by
    have hh := row_sq_sum_le_of_normalization hε (lt_of_le_of_lt hsmall (by norm_num)) hG hA i
    have hd : 0 < 1 - (n : ℝ) * ε := by linarith
    have hbound : (1 - (n : ℝ) * ε)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div]
      apply (div_le_iff₀ hd).mpr
      linarith
    exact hh.trans hbound
  have hAb := abs_entry_le_two_of_row_sq_le_two A hrow
  have hLrow (i : Fin n) : ∑ j, L i j ^ 2 ≤ 2 := by
    have hn : (1 : ℝ) ≤ n := by
      exact_mod_cast (show 1 ≤ n by have := i.isLt; omega)
    have hε1 : ε ≤ 1 := by nlinarith
    have hh := congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hLL
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] at hh
    have hb := (abs_le.mp (hG i i)).2
    simp only [ite_true] at hb
    rw [hh]
    linarith
  have hLb := abs_entry_le_two_of_row_sq_le_two L hLrow
  refine ⟨hLt, hLL, hAb, hLb, fun i => ?_⟩
  have hprod : A i i * L i i = 1 := by
    simpa only [lower_triangular_mul_diagonal hAt hLt i, one_apply_eq] using
      congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hAL
  have hpos : 0 < L i i := by nlinarith [hAp i]
  have hbound : A i i ≤ 2 := (le_abs_self _).trans (hAb i i)
  nlinarith
end Matrix

namespace Matrix
open Finset
variable {n : ℕ}

private theorem lower_factor_off_diagonal_bound
    {L G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hLt : L.IsLowerTriangular) (hLL : L * L.transpose = G)
    (hLb : ∀ i j, |L i j| ≤ 2) (hLd : ∀ i, 1 / 2 ≤ L i i)
    (hG : ∀ i j, i ≠ j → |G i j| ≤ ε) :
    ∀ i j, j < i → |L i j| ≤ (4 * (n : ℝ) + 2) ^ n * ε := by
  let D : ℝ := 4 * (n : ℝ) + 2
  have hD : 1 ≤ D := by dsimp only [D]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hpow (m : ℕ) : 1 ≤ D ^ m := one_le_pow₀ hD
  have main (m : ℕ) : ∀ i j : Fin n, j.val < m → j < i →
      |L i j| ≤ D ^ m * ε := by
    induction m with
    | zero => intro i j hj; omega
    | succ m ih =>
      intro i j hj hji
      by_cases hjm : j.val < m
      · exact (ih i j hjm hji).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD (Nat.le_succ m)) hε)
      have hjeq : j.val = m := by omega
      let f : Fin n → ℝ := fun k => if k = j then 0 else L i k * L j k
      have hf (k : Fin n) : |f k| ≤ 2 * D ^ m * ε := by
        by_cases hkj : k = j
        · simp only [f, hkj, ite_true, abs_zero]
          positivity
        rcases lt_or_gt_of_ne hkj with h | h
        · have hk : k.val < m := by omega
          have hb := ih j k hk h
          simp only [f, ite_eq_right hkj, abs_mul]
          exact (mul_le_mul (hLb i k) hb (abs_nonneg _) (by norm_num)).trans_eq (by ring)
        · have hz : L j k = 0 := hLt h
          simp only [f, ite_eq_right hkj, hz, mul_zero, abs_zero]
          positivity
      have hs : |∑ k, f k| ≤ (n : ℝ) * (2 * D ^ m * ε) := by
        calc
          |∑ k, f k| ≤ ∑ k, |f k| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin n, 2 * D ^ m * ε := sum_le_sum fun k _ => hf k
          _ = _ := by simp
      have heq : (∑ k, f k) + L i j * L j j = G i j := by
        calc
          (∑ k, f k) + L i j * L j j =
              (∑ k, f k) + ∑ k : Fin n, if k = j then L i j * L j j else 0 := by simp
          _ = ∑ k, L i k * L j k := by
            rw [← sum_add_distrib]
            apply sum_congr rfl
            intro k _
            by_cases hkj : k = j <;> simp [f, hkj]
          _ = G i j := by
            simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
              congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i j) hLL
      have hjp : 0 ≤ L j j := le_trans (by norm_num) (hLd j)
      have hh : |L i j| * L j j ≤ ε + (n : ℝ) * (2 * D ^ m * ε) := by
        calc
          |L i j| * L j j = |L i j * L j j| := by rw [abs_mul, abs_of_nonneg hjp]
          _ = |G i j - ∑ k, f k| := by rw [← heq]; congr 1; ring
          _ ≤ |G i j| + |∑ k, f k| := abs_sub _ _
          _ ≤ ε + (n : ℝ) * (2 * D ^ m * ε) := add_le_add (hG i j hji.ne') hs
      have hsmall : ε ≤ D ^ m * ε := le_mul_of_one_le_left hε (hpow m)
      have hrow : |L i j| ≤ 2 * ε + 4 * (n : ℝ) * D ^ m * ε := by
        nlinarith [hLd j, abs_nonneg (L i j)]
      rw [pow_succ]
      dsimp only [D] at hrow hsmall ⊢
      nlinarith
  exact fun i j hij => main n i j j.isLt hij
end Matrix

namespace Matrix
open Finset
variable {n : ℕ}

private theorem lower_factor_close_identity
    {L G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hLt : L.IsLowerTriangular) (hLL : L * L.transpose = G)
    (hLb : ∀ i j, |L i j| ≤ 2) (hLd : ∀ i, 1 / 2 ≤ L i i)
    (hG : ∀ i j, |G i j - if i = j then 1 else 0| ≤ ε) :
    ∀ i j, |L i j - if i = j then 1 else 0| ≤
      (1 + (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) ^ n) * ε := by
  let D : ℝ := (4 * (n : ℝ) + 2) ^ n
  have hD : 0 ≤ D := by positivity
  have hoff : ∀ i j, j < i → |L i j| ≤ D * ε :=
    lower_factor_off_diagonal_bound hε hLt hLL hLb hLd
      (fun i j hij => by simpa only [hij, ite_false, sub_zero] using hG i j)
  have hc : D * ε ≤ (1 + (2 * (n : ℝ) + 1) * D) * ε := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith [mul_nonneg hD hε, mul_nonneg hn (mul_nonneg hD hε)]
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    let f : Fin n → ℝ := fun k => if k = i then 0 else L i k ^ 2
    have hf0 (k : Fin n) : 0 ≤ f k := by dsimp only [f]; split_ifs <;> positivity
    have hfb (k : Fin n) : f k ≤ 2 * D * ε := by
      by_cases hki : k = i
      · simp only [f, hki, ite_true]
        positivity
      rcases lt_or_gt_of_ne hki with h | h
      · have hb := hoff i k h
        have hb2 := hLb i k
        have hh := mul_le_mul hb2 hb (abs_nonneg (L i k)) (by norm_num : (0 : ℝ) ≤ 2)
        simpa only [f, ite_eq_right hki, ← pow_two, sq_abs, mul_assoc] using hh
      · simp only [f, ite_eq_right hki, hLt h, zero_pow (by decide : 2 ≠ 0)]
        positivity
    have hs0 : 0 ≤ ∑ k, f k := sum_nonneg fun k _ => hf0 k
    have hs : (∑ k, f k) ≤ (n : ℝ) * (2 * D * ε) := by
      calc
        (∑ k, f k) ≤ ∑ _k : Fin n, 2 * D * ε := sum_le_sum fun k _ => hfb k
        _ = _ := by simp
    have heq : (∑ k, f k) + L i i ^ 2 = G i i := by
      calc
        (∑ k, f k) + L i i ^ 2 =
            (∑ k, f k) + ∑ k : Fin n, if k = i then L i i ^ 2 else 0 := by simp
        _ = ∑ k, L i k ^ 2 := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro k _
          by_cases hki : k = i <;> simp [f, hki]
        _ = G i i := by
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two] using
            congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i i) hLL
    have hg := abs_le.mp (hG i i)
    simp only [ite_true] at hg
    have hpos : 0 ≤ L i i := le_trans (by norm_num) (hLd i)
    have hsmall : |L i i - 1| ≤ ε + (n : ℝ) * (2 * D * ε) := by
      by_cases hi : 1 ≤ L i i
      · rw [abs_of_nonneg (sub_nonneg.mpr hi)]
        nlinarith [mul_nonneg hpos (sub_nonneg.mpr hi)]
      · have hi' : L i i ≤ 1 := (lt_of_not_ge hi).le
        rw [abs_of_nonpos (sub_nonpos.mpr hi')]
        nlinarith [mul_nonneg hpos (sub_nonneg.mpr hi')]
    change |L i i - 1| ≤ (1 + (2 * (n : ℝ) + 1) * D) * ε
    nlinarith [mul_nonneg hD hε]
  · simp only [hij, ite_false, sub_zero]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [hLt h, abs_zero]
      positivity
    · exact (hoff i j h).trans hc
end Matrix

namespace Matrix
open Finset
variable {n : ℕ}

/-- A positive lower triangular normalization is linearly close to the identity
when its original Gram matrix is entrywise close. The explicit constant depends
only on the matrix size and is intentionally not optimized. -/
theorem entrywise_sub_one_le_of_positive_lower_triangular_normalization
    {A G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hAt : A.IsLowerTriangular) (hAp : ∀ i, 0 < A i i)
    (hε : 0 ≤ ε) (hsmall : (n : ℝ) * ε ≤ 1 / 2)
    (hG : ∀ i j, |G i j - if i = j then 1 else 0| ≤ ε)
    (hA : A * G * A.transpose = 1) (i j : Fin n) :
    |A i j - if i = j then 1 else 0| ≤
      (2 * (n : ℝ) * (1 + (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) ^ n)) * ε := by
  obtain ⟨hLt, hLL, hAb, hLb, hLd⟩ := inverse_factor_bounds hAt hAp hε hsmall hG hA
  let L := A⁻¹
  let C : ℝ := 1 + (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) ^ n
  have hC : 0 ≤ C := by positivity
  have hclose : ∀ i j, |L i j - if i = j then 1 else 0| ≤ C * ε :=
    lower_factor_close_identity hε hLt hLL hLb hLd hG
  have hdet : 0 < A.det := by
    rw [Matrix.det_of_isLowerTriangular A hAt]
    exact prod_pos fun i _ => hAp i
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hdet.ne')
  have hAL : A * L = 1 := mul_inv_of_invertible A
  have heq : A i j - (if i = j then 1 else 0) =
      ∑ k, A i k * ((if k = j then 1 else 0) - L k j) := by
    have hh : A - 1 = A * (1 - L) := by rw [mul_sub, mul_one, hAL]
    simpa only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply] using
      congrArg (fun T : Matrix (Fin n) (Fin n) ℝ => T i j) hh
  rw [heq]
  calc
    |∑ k, A i k * ((if k = j then 1 else 0) - L k j)|
        ≤ ∑ k, |A i k| * |L k j - if k = j then 1 else 0| := by
      simpa only [abs_mul, abs_sub_comm] using abs_sum_le_sum_abs
        (fun k : Fin n => A i k * ((if k = j then 1 else 0) - L k j)) univ
    _ ≤ ∑ _k : Fin n, 2 * (C * ε) := by
      apply sum_le_sum
      intro k _
      exact mul_le_mul (hAb i k) (hclose k j) (abs_nonneg _) (by norm_num)
    _ = (2 * (n : ℝ) * C) * ε := by simp; ring
end Matrix

namespace Matrix
open Finset
open scoped Matrix.Norms.Operator NNReal
variable {n : ℕ}

private theorem linfty_norm_le_of_entrywise_bound
    (A : Matrix (Fin n) (Fin n) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ i j, |A i j| ≤ b) : ‖A‖ ≤ (n : ℝ) * b := by
  rw [Matrix.linfty_opNorm_def]
  have hsum (i : Fin n) : (∑ j, ‖A i j‖₊ : ℝ≥0) ≤ ⟨(n : ℝ) * b, by positivity⟩ := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_sum, coe_nnnorm, Real.norm_eq_abs]
    calc
      (∑ j, |A i j|) ≤ ∑ _j : Fin n, b := sum_le_sum fun j _ => hA i j
      _ = _ := by simp; rfl
  exact_mod_cast (Finset.sup_le (fun i _ => hsum i))

/-- The canonical ℓ∞ operator norm of the normalization error is O(ε), with
an explicit constant depending only on the matrix dimension. -/
theorem linfty_norm_sub_one_le_of_positive_lower_triangular_normalization
    {A G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hAt : A.IsLowerTriangular) (hAp : ∀ i, 0 < A i i)
    (hε : 0 ≤ ε) (hsmall : (n : ℝ) * ε ≤ 1 / 2)
    (hG : ∀ i j, |G i j - if i = j then 1 else 0| ≤ ε)
    (hA : A * G * A.transpose = 1) :
    ‖A - 1‖ ≤
      (2 * (n : ℝ) ^ 2 * (1 + (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) ^ n)) * ε := by
  have h := linfty_norm_le_of_entrywise_bound (A - 1) (by positivity)
    (fun i j => entrywise_sub_one_le_of_positive_lower_triangular_normalization
      hAt hAp hε hsmall hG hA i j)
  convert h using 1
  ring
end Matrix

namespace Matrix
open Finset
open scoped Matrix.Norms.Operator NNReal
variable {n : ℕ}

/-- Two positive triangular row operations with small Gram errors for the same
positive-semidefinite form differ multiplicatively by O(ε). This is the algebraic
comparison in CN Claim 1, in the canonical ℓ∞ operator norm. -/
theorem linfty_norm_transition_sub_one_le_of_gram_close
    {A B G : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hG : G.PosSemidef)
    (hAt : A.IsLowerTriangular) (hBt : B.IsLowerTriangular)
    (hAp : ∀ i, 0 < A i i) (hBp : ∀ i, 0 < B i i)
    (hε : 0 ≤ ε) (hsmall : (n : ℝ) * ε ≤ 1 / 2)
    (hAG : ∀ i j, |(A * G * A.transpose) i j - if i = j then 1 else 0| ≤ ε)
    (hBG : ∀ i j, |(B * G * B.transpose) i j - if i = j then 1 else 0| ≤ ε) :
    ‖A * B⁻¹ - 1‖ ≤
      (8 * (n : ℝ) ^ 3 * (1 + (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) ^ n)) * ε := by
  have hstrict : (n : ℝ) * ε < 1 := lt_of_le_of_lt hsmall (by norm_num)
  have hH : (A * G * A.transpose).PosDef := by
    have hp : (A * G * A.transpose).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hG.mul_mul_conjTranspose_same A
    exact hp.posDef_iff_det_ne_zero.mpr (det_ne_zero_of_entrywise_close hstrict hAG)
  have hK : (B * G * B.transpose).PosDef := by
    have hp : (B * G * B.transpose).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hG.mul_mul_conjTranspose_same B
    exact hp.posDef_iff_det_ne_zero.mpr (det_ne_zero_of_entrywise_close hstrict hBG)
  obtain ⟨R, hRt, hRp, hRdet, hR⟩ := hH.exists_lower_triangular_normalization
  obtain ⟨S, hSt, hSp, _hSdet, hS⟩ := hK.exists_lower_triangular_normalization
  have hRA : (R * A) * G * (R * A).transpose = 1 := by
    simpa only [Matrix.transpose_mul, mul_assoc] using hR
  have hSB : (S * B) * G * (S * B).transpose = 1 := by
    simpa only [Matrix.transpose_mul, mul_assoc] using hS
  have hRAp (i : Fin n) : 0 < (R * A) i i := by
    rw [lower_triangular_mul_diagonal hRt hAt i]
    exact mul_pos (hRp i) (hAp i)
  have hSBp (i : Fin n) : 0 < (S * B) i i := by
    rw [lower_triangular_mul_diagonal hSt hBt i]
    exact mul_pos (hSp i) (hBp i)
  have heq : R * A = S * B :=
    eq_of_lower_triangular_positive_normalizations (hRt.mul hAt) (hSt.mul hBt)
      hRAp hSBp hRA hSB
  have hBdet : 0 < B.det := by
    rw [Matrix.det_of_isLowerTriangular B hBt]
    exact prod_pos fun i _ => hBp i
  let : Invertible B := Matrix.invertibleOfIsUnitDet B (isUnit_iff_ne_zero.mpr hBdet.ne')
  let : Invertible R := Matrix.invertibleOfIsUnitDet R (isUnit_iff_ne_zero.mpr hRdet.ne')
  have htransition : A * B⁻¹ = R⁻¹ * S := by
    calc
      A * B⁻¹ = (R⁻¹ * (R * A)) * B⁻¹ := by
        rw [← mul_assoc R⁻¹, inv_mul_of_invertible, one_mul]
      _ = (R⁻¹ * (S * B)) * B⁻¹ := by rw [heq]
      _ = R⁻¹ * S := by simp only [mul_assoc, mul_inv_of_invertible, mul_one]
  have hinv : ‖R⁻¹‖ ≤ 2 * (n : ℝ) := by
    obtain ⟨_, _, _, hb, _⟩ := inverse_factor_bounds hRt hRp hε hsmall hAG hR
    simpa only [mul_comm] using linfty_norm_le_of_entrywise_bound R⁻¹ (by norm_num) hb
  let C : ℝ := 2 * (n : ℝ) ^ 2 *
    (1 + (2 * (n : ℝ) + 1) * (4 * (n : ℝ) + 2) ^ n)
  have hRn : ‖R - 1‖ ≤ C * ε :=
    linfty_norm_sub_one_le_of_positive_lower_triangular_normalization
      hRt hRp hε hsmall hAG hR
  have hSn : ‖S - 1‖ ≤ C * ε :=
    linfty_norm_sub_one_le_of_positive_lower_triangular_normalization
      hSt hSp hε hsmall hBG hS
  have hd : ‖S - R‖ ≤ C * ε + C * ε := by
    calc
      ‖S - R‖ = ‖(S - 1) - (R - 1)‖ := by congr 1; abel
      _ ≤ ‖S - 1‖ + ‖R - 1‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hSn hRn
  have herr : A * B⁻¹ - 1 = R⁻¹ * (S - R) := by
    rw [htransition, mul_sub, inv_mul_of_invertible]
  rw [herr]
  calc
    ‖R⁻¹ * (S - R)‖ ≤ ‖R⁻¹‖ * ‖S - R‖ := norm_mul_le _ _
    _ ≤ (2 * (n : ℝ)) * (C * ε + C * ε) :=
      mul_le_mul hinv hd (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [C]; ring
end Matrix
