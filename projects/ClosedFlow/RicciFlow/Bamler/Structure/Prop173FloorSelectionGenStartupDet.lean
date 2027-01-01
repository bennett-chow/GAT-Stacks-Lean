/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A determinant perturbation bound

For the startup estimate of the `k`-coordinate stopping test (Bamler III,
arXiv:2009.03243v2, `Lem_R_omega_n2_omega`) the prefix Jacobians `|ω_l| = (det G_l)^{1/2}`
are compared with `1` through the entries of `G_l - 1`:
`|det M - 1| ≤ l! 2^l (l^2)^l Σ_{i,j} (|D_ij| + |D_ij|^{l+1})`, `D = M - 1`, and
`|√a - 1| ≤ |a - 1|` for every real `a`.
-/

set_option autoImplicit false
noncomputable section
open Finset

namespace RicciFlow.Bamler.Structure

/-- Telescoping bound for products of numbers bounded by `c ≥ 1`. -/
theorem abs_prod_sub_prod_le_of_abs_le : ∀ {l : ℕ} (a b : Fin l → ℝ) {c : ℝ}, 1 ≤ c →
    (∀ i, |a i| ≤ c) → (∀ i, |b i| ≤ c) →
    |∏ i, a i - ∏ i, b i| ≤ c ^ l * ∑ i, |a i - b i|
  | 0, a, b, c, _, _, _ => by simp
  | m + 1, a, b, c, hc, ha, hb => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := abs_prod_sub_prod_le_of_abs_le (fun i => a i.succ) (fun i => b i.succ) hc
      (fun i => ha i.succ) (fun i => hb i.succ)
    have hc0 : 0 ≤ c := zero_le_one.trans hc
    have hP : |∏ i : Fin m, a i.succ| ≤ c ^ m := by
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i : Fin m, c :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ha i.succ)
        _ = c ^ m := by simp
    have hcm : c ^ m ≤ c ^ (m + 1) := pow_le_pow_right₀ hc (Nat.le_succ m)
    have hsplit : a 0 * ∏ i : Fin m, a i.succ - b 0 * ∏ i : Fin m, b i.succ =
        (a 0 - b 0) * ∏ i : Fin m, a i.succ +
          b 0 * (∏ i : Fin m, a i.succ - ∏ i : Fin m, b i.succ) := by ring
    rw [hsplit]
    have h1 : |(a 0 - b 0) * ∏ i : Fin m, a i.succ| ≤ c ^ (m + 1) * |a 0 - b 0| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hP.trans hcm) (abs_nonneg _)
    have h2 : |b 0 * (∏ i : Fin m, a i.succ - ∏ i : Fin m, b i.succ)| ≤
        c ^ (m + 1) * ∑ i : Fin m, |a i.succ - b i.succ| := by
      rw [abs_mul, pow_succ, mul_comm (c ^ m) c, mul_assoc]
      exact mul_le_mul (hb 0) ih (abs_nonneg _) hc0
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring

/-- The total entry error `Σ_{i,j} |M_ij - 1_ij|`. -/
def matrixOneError {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) : ℝ :=
  ∑ i, ∑ j, |M i j - (1 : Matrix (Fin l) (Fin l) ℝ) i j|

theorem matrixOneError_nonneg {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    0 ≤ matrixOneError M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_entry_sub_one_le_matrixOneError {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ)
    (a b : Fin l) :
    |M a b - (1 : Matrix (Fin l) (Fin l) ℝ) a b| ≤ matrixOneError M := by
  unfold matrixOneError
  calc
    _ ≤ ∑ j, |M a j - (1 : Matrix (Fin l) (Fin l) ℝ) a j| :=
      Finset.single_le_sum (f := fun j => |M a j - (1 : Matrix (Fin l) (Fin l) ℝ) a j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    _ ≤ _ := Finset.single_le_sum
        (f := fun i => ∑ j, |M i j - (1 : Matrix (Fin l) (Fin l) ℝ) i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)

/-- Leibniz bound: `|det M - 1| ≤ l! (1 + e)^l e`. -/
theorem abs_det_sub_one_le_factorial {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    |M.det - 1| ≤ (l.factorial : ℝ) * ((1 + matrixOneError M) ^ l * matrixOneError M) := by
  set e := matrixOneError M with he
  have he0 : 0 ≤ e := matrixOneError_nonneg M
  have hone (a b : Fin l) : |(1 : Matrix (Fin l) (Fin l) ℝ) a b| ≤ 1 + e := by
    rw [Matrix.one_apply]
    split_ifs <;> simp <;> linarith only [he0]
  have hM (a b : Fin l) : |M a b| ≤ 1 + e := by
    have h1 := abs_entry_sub_one_le_matrixOneError M a b
    have h2 : |(1 : Matrix (Fin l) (Fin l) ℝ) a b| ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    calc
      |M a b| = |(M a b - (1 : Matrix (Fin l) (Fin l) ℝ) a b) +
          (1 : Matrix (Fin l) (Fin l) ℝ) a b| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ e + 1 := add_le_add h1 h2
      _ = 1 + e := add_comm _ _
  have hperm (σ : Equiv.Perm (Fin l)) :
      ∑ i, |M (σ i) i - (1 : Matrix (Fin l) (Fin l) ℝ) (σ i) i| ≤ e := by
    rw [he, matrixOneError, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum
      (f := fun j => |M j i - (1 : Matrix (Fin l) (Fin l) ℝ) j i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (σ i))
  have hdet : M.det - 1 = ∑ σ : Equiv.Perm (Fin l), (Equiv.Perm.sign σ : ℤ) •
      (∏ i, M (σ i) i - ∏ i, (1 : Matrix (Fin l) (Fin l) ℝ) (σ i) i) := by
    conv_lhs => rw [← Matrix.det_one (n := Fin l) (R := ℝ), Matrix.det_apply M,
      Matrix.det_apply (1 : Matrix (Fin l) (Fin l) ℝ), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Units.smul_def, Units.smul_def, smul_sub]
  rw [hdet]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin l), |(Equiv.Perm.sign σ : ℤ) •
        (∏ i, M (σ i) i - ∏ i, (1 : Matrix (Fin l) (Fin l) ℝ) (σ i) i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin l), (1 + e) ^ l * e := by
      apply Finset.sum_le_sum
      intro σ _
      have hs : |(Equiv.Perm.sign σ : ℤ) •
          (∏ i, M (σ i) i - ∏ i, (1 : Matrix (Fin l) (Fin l) ℝ) (σ i) i)| =
          |∏ i, M (σ i) i - ∏ i, (1 : Matrix (Fin l) (Fin l) ℝ) (σ i) i| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · simp [h]
        · rw [h]
          simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, abs_neg]
      rw [hs]
      have hc : 1 ≤ 1 + e := by linarith only [he0]
      exact (abs_prod_sub_prod_le_of_abs_le (fun i => M (σ i) i)
        (fun i => (1 : Matrix (Fin l) (Fin l) ℝ) (σ i) i) hc (fun i => hM _ _)
        (fun i => hone _ _)).trans
        (mul_le_mul_of_nonneg_left (hperm σ) (pow_nonneg (by linarith only [he0]) _))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]

/-- `(1 + e)^l e ≤ 2^l (e + e^{l+1})` for `e ≥ 0`. -/
theorem one_add_pow_mul_le {e : ℝ} (he : 0 ≤ e) (l : ℕ) :
    (1 + e) ^ l * e ≤ 2 ^ l * (e + e ^ (l + 1)) := by
  have hmax : 1 + e ≤ 2 * max 1 e := by
    rcases le_total 1 e with h | h
    · rw [max_eq_right h]; linarith only [h]
    · rw [max_eq_left h]; linarith only [h]
  have hpow : max 1 e ^ l ≤ 1 + e ^ l := by
    rcases le_total 1 e with h | h
    · rw [max_eq_right h]; linarith only [pow_nonneg he l]
    · rw [max_eq_left h, one_pow]; linarith only [pow_nonneg he l]
  calc
    (1 + e) ^ l * e ≤ (2 * max 1 e) ^ l * e :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [he]) hmax l) he
    _ = 2 ^ l * (max 1 e ^ l * e) := by ring
    _ ≤ 2 ^ l * ((1 + e ^ l) * e) := by gcongr
    _ = 2 ^ l * (e + e ^ (l + 1)) := by ring

/-- The constant of the determinant perturbation bound. -/
def detPerturbationConstant (l : ℕ) : ℝ := (l.factorial : ℝ) * 2 ^ l * ((l : ℝ) ^ 2) ^ l

theorem detPerturbationConstant_nonneg (l : ℕ) : 0 ≤ detPerturbationConstant l := by
  unfold detPerturbationConstant
  positivity

/-- The determinant perturbation constant is monotone. -/
theorem detPerturbationConstant_mono {l m : ℕ} (h : l ≤ m) :
    detPerturbationConstant l ≤ detPerturbationConstant m := by
  unfold detPerturbationConstant
  have hf : (l.factorial : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le h
  have h2 : (2 : ℝ) ^ l ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) h
  have hq : ((l : ℝ) ^ 2) ^ l ≤ ((m : ℝ) ^ 2) ^ m := by
    rcases Nat.eq_zero_or_pos l with hl | hl
    · subst hl
      simp only [pow_zero]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      · exact one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hm))
    · have hl1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hl)
      calc
        ((l : ℝ) ^ 2) ^ l ≤ ((m : ℝ) ^ 2) ^ l :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast h) 2) l
        _ ≤ ((m : ℝ) ^ 2) ^ m :=
          pow_le_pow_right₀ (hl1.trans (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast h) 2)) h
  have h0 : (0 : ℝ) ≤ 2 ^ l := by positivity
  calc
    _ ≤ (m.factorial : ℝ) * 2 ^ l * ((l : ℝ) ^ 2) ^ l := by gcongr
    _ ≤ (m.factorial : ℝ) * 2 ^ m * ((l : ℝ) ^ 2) ^ l := by gcongr
    _ ≤ _ := by gcongr

/-- **Determinant perturbation.** `|det M - 1| ≤ c_l Σ_{i,j} (|D_ij| + |D_ij|^{l+1})`,
`D = M - 1`. -/
theorem abs_det_sub_one_le_entries {l : ℕ} (M : Matrix (Fin l) (Fin l) ℝ) :
    |M.det - 1| ≤ detPerturbationConstant l *
      ∑ i, ∑ j, (|M i j - (1 : Matrix (Fin l) (Fin l) ℝ) i j| +
        |M i j - (1 : Matrix (Fin l) (Fin l) ℝ) i j| ^ (l + 1)) := by
  set e := matrixOneError M with he
  have he0 : 0 ≤ e := matrixOneError_nonneg M
  let f : Fin l × Fin l → ℝ := fun p => |M p.1 p.2 - (1 : Matrix (Fin l) (Fin l) ℝ) p.1 p.2|
  have hef : e = ∑ p, f p := by
    rw [he, matrixOneError, ← Finset.univ_product_univ, Finset.sum_product]
  have hjen := pow_sum_le_card_mul_sum_pow (s := (Finset.univ : Finset (Fin l × Fin l)))
    (f := f) (fun p _ => abs_nonneg _) l
  rw [← hef, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hjen
  have hsum : ∑ i, ∑ j, (|M i j - (1 : Matrix (Fin l) (Fin l) ℝ) i j| +
      |M i j - (1 : Matrix (Fin l) (Fin l) ℝ) i j| ^ (l + 1)) =
      e + ∑ p, f p ^ (l + 1) := by
    rw [hef, ← Finset.sum_add_distrib, ← Finset.univ_product_univ, Finset.sum_product]
  rw [hsum]
  have hcast : ((l * l : ℕ) : ℝ) = (l : ℝ) ^ 2 := by push_cast; ring
  rw [hcast] at hjen
  have hq0 : 0 ≤ ((l : ℝ) ^ 2) ^ l := by positivity
  have hq1 : 1 ≤ ((l : ℝ) ^ 2) ^ l ∨ l = 0 := by
    rcases Nat.eq_zero_or_pos l with hl | hl
    · exact Or.inr hl
    · exact Or.inl (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hl)))
  have hfp : 0 ≤ ∑ p, f p ^ (l + 1) := Finset.sum_nonneg fun p _ => pow_nonneg (abs_nonneg _) _
  have hmain : e + e ^ (l + 1) ≤ ((l : ℝ) ^ 2) ^ l * (e + ∑ p, f p ^ (l + 1)) := by
    rcases hq1 with h1 | h0
    · nlinarith only [h1, hjen, he0, hfp]
    · subst h0
      have hez : e = 0 := by rw [hef]; simp
      simp [hez]
  calc
    |M.det - 1| ≤ (l.factorial : ℝ) * ((1 + e) ^ l * e) := abs_det_sub_one_le_factorial M
    _ ≤ (l.factorial : ℝ) * (2 ^ l * (e + e ^ (l + 1))) := by
      exact mul_le_mul_of_nonneg_left (one_add_pow_mul_le he0 l) (by positivity)
    _ ≤ (l.factorial : ℝ) * (2 ^ l * (((l : ℝ) ^ 2) ^ l * (e + ∑ p, f p ^ (l + 1)))) := by
      gcongr
    _ = _ := by unfold detPerturbationConstant; ring

/-- `|√a - 1| ≤ |a - 1|` for every real `a`. -/
theorem abs_sqrt_sub_one_le_real (a : ℝ) : |Real.sqrt a - 1| ≤ |a - 1| := by
  rcases le_or_gt 0 a with ha | ha
  · have hs := Real.sq_sqrt ha
    have hn := Real.sqrt_nonneg a
    calc
      _ ≤ |Real.sqrt a - 1| * (Real.sqrt a + 1) :=
        le_mul_of_one_le_right (abs_nonneg _) (by linarith only [hn])
      _ = |a - 1| := by
        rw [← abs_of_nonneg (by linarith only [hn] : 0 ≤ Real.sqrt a + 1), ← abs_mul]
        congr 1
        nlinarith only [hs]
  · rw [Real.sqrt_eq_zero'.mpr ha.le, abs_of_neg (by linarith only [ha] : a - 1 < 0)]
    norm_num
    linarith only [ha]

/-- `(√a)^2 ≤ 1 + |a - 1|` for every real `a`. -/
theorem sqrt_sq_le_one_add_abs_sub_one (a : ℝ) : Real.sqrt a ^ 2 ≤ 1 + |a - 1| := by
  rcases le_or_gt 0 a with ha | ha
  · rw [Real.sq_sqrt ha]
    linarith only [le_abs_self (a - 1)]
  · rw [Real.sqrt_eq_zero'.mpr ha.le]
    linarith only [abs_nonneg (a - 1), (by norm_num : (0 : ℝ) ^ 2 = 0)]

/-- `x^m ≤ x + x^K` for `0 ≤ x` and `1 ≤ m ≤ K`. -/
theorem pow_le_self_add_pow {x : ℝ} (hx : 0 ≤ x) {m K : ℕ} (hm : 1 ≤ m) (hmK : m ≤ K) :
    x ^ m ≤ x + x ^ K := by
  rcases le_total x 1 with h | h
  · have := pow_le_pow_of_le_one hx h hm
    rw [pow_one] at this
    linarith only [this, pow_nonneg hx K]
  · linarith only [pow_le_pow_right₀ h hmK, hx]

end RicciFlow.Bamler.Structure
