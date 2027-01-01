import Continuation.DiracSpinBivector.BivectorAlgebra

/-! Clifford contractions of real alternating tensors in the original representation. -/
noncomputable section
open scoped Matrix
namespace Smoothability.PositiveCliffordQuaternionic
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ
local notation "γ" => fun i : Fin 4 => symbol (Pi.single i 1)

private theorem sum_cycle {V : Type*} [AddCommMonoid V]
    (f : Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem gamma_pair_commutator (i j k : Fin 4) :
    γ i * γ j * γ k - γ k * γ i * γ j =
      (if j = k then (2 : ℂ) • γ i else 0) -
        (if i = k then (2 : ℂ) • γ j else 0) := by
  rw [symbol_pair_commutator]
  by_cases hj : j = k <;> by_cases hi : i = k <;>
    simp [eq_comm, hj, hi, two_smul]

private theorem gamma_triple_swap (i j k : Fin 4) :
    γ i * γ k * γ j = - (γ i * γ j * γ k) +
      (if j = k then (2 : ℂ) • γ i else 0) := by
  have h := congrArg (fun A : Mat => γ i * A)
    (symbol_mul_add_swap (Pi.single k 1) (Pi.single j 1))
  simp only [mul_add, ← mul_assoc] at h
  have hc : γ i * γ k * γ j + γ i * γ j * γ k =
      (if j = k then (2 : ℂ) • γ i else 0) := by
    simpa [Pi.single_apply, eq_comm, two_smul, mul_add] using h
  rw [← hc]
  abel

/-- The cyclic identity contracts three original Clifford factors to its metric trace. -/
theorem symbol_triple_contraction
    (R : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hsk : ∀ i j k, R i j k = -R j i k)
    (hcyc : ∀ i j k, R i j k + R j k i + R k i j = 0) :
    (∑ i, ∑ j, ∑ k, (R i j k : ℂ) • (γ i * γ j * γ k)) =
      (2 : ℂ) • ∑ i, ∑ j, (R i j j : ℂ) • γ i := by
  let S : Mat := ∑ i, ∑ j, ∑ k, (R i j k : ℂ) • (γ i * γ j * γ k)
  let U : Mat := ∑ i, ∑ j, (R i j j : ℂ) • γ i
  let C : Mat := ∑ i, ∑ j, ∑ k, (R i j k : ℂ) • (γ k * γ i * γ j)
  let D : Mat := ∑ i, ∑ j, ∑ k, (R i j k : ℂ) • (γ j * γ k * γ i)
  have hz : S + C + D = 0 := by
    have hc := sum_cycle (fun i j k => (R i j k : ℂ) • (γ k * γ i * γ j))
    have hd := sum_cycle (fun i j k => (R k i j : ℂ) • (γ i * γ j * γ k))
    change _ = C at hc
    change D = _ at hd
    rw [← hc, hd]
    simp only [S, ← Finset.sum_add_distrib, ← add_smul, ← Complex.ofReal_add, hcyc,
      Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
  have hv : (∑ i, ∑ j, (R i j i : ℂ) • γ j) = -U := by
    rw [Finset.sum_comm]
    change (∑ i, ∑ j, (R j i j : ℂ) • γ i) = -U
    simp only [U, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsk j i j, Complex.ofReal_neg, neg_smul]
  have hSC : S - C = (4 : ℂ) • U := by
    simp only [S, C, ← Finset.sum_sub_distrib, ← smul_sub, gamma_pair_commutator]
    simp only [smul_sub, Finset.sum_sub_distrib]
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      smul_comm (R _ _ _ : ℂ) (2 : ℂ), ← Finset.smul_sum]
    rw [hv]
    change (2 : ℂ) • U - (2 : ℂ) • -U = (4 : ℂ) • U
    module
  have hD : D = S - (2 : ℂ) • U := by
    dsimp only [D]
    rw [Finset.sum_comm]
    change (∑ i, ∑ j, ∑ k, (R j i k : ℂ) • (γ i * γ k * γ j)) = _
    have heq (i j k : Fin 4) : (R j i k : ℂ) • (γ i * γ k * γ j) =
        (R i j k : ℂ) • (γ i * γ j * γ k) -
          (if j = k then (2 : ℂ) • ((R i j k : ℂ) • γ i) else 0) := by
      rw [hsk j i k, Complex.ofReal_neg, neg_smul, gamma_triple_swap]
      split_ifs <;> module
    simp only [heq, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.smul_sum]
    rfl
  change S = (2 : ℂ) • U
  rw [hD] at hz
  have hC := sub_eq_iff_eq_add.mp hSC
  have hfinal : (3 : ℂ) • (S - (2 : ℂ) • U) = 0 := by
    ext a b
    have hz' := congrFun (congrFun hz a) b
    have hC' := congrFun (congrFun hC a) b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.zero_apply] at hz' hC' ⊢
    linear_combination hz' + hC' 
  exact sub_eq_zero.mp ((smul_eq_zero.mp hfinal).resolve_left (by norm_num))

/-- A real symmetric coefficient contracts two original Clifford factors to its trace. -/
theorem symbol_pair_contraction (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A.transpose = A) :
    (∑ i, ∑ j, (A i j : ℂ) • (γ i * γ j)) = ((Matrix.trace A : ℝ) : ℂ) • (1 : Mat) := by
  let T : Mat := ∑ i, ∑ j, (A i j : ℂ) • (γ i * γ j)
  have hswap : (∑ i, ∑ j, (A i j : ℂ) • (γ j * γ i)) = T := by
    rw [Finset.sum_comm]
    change (∑ i, ∑ j, (A.transpose i j : ℂ) • (γ i * γ j)) = T
    rw [hA]
  have hpair (i j : Fin 4) : γ i * γ j + γ j * γ i =
      if i = j then (2 : ℂ) • (1 : Mat) else 0 := by
    simpa [Pi.single_apply, eq_comm, two_smul] using
      symbol_mul_add_swap (Pi.single i 1) (Pi.single j 1)
  have htwo : (2 : ℂ) • T =
      (2 : ℂ) • (((Matrix.trace A : ℝ) : ℂ) • (1 : Mat)) := by
    calc
      (2 : ℂ) • T = T + T := two_smul ℂ T
      _ = T + (∑ i, ∑ j, (A i j : ℂ) • (γ j * γ i)) :=
        congrArg (fun B : Mat => T + B) hswap.symm
      _ = _ := by
        simp only [T, ← Finset.sum_add_distrib, ← smul_add, hpair, smul_ite,
          smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [smul_comm]
        simp only [← Finset.sum_smul, ← Complex.ofReal_sum, Matrix.trace, Matrix.diag]
  exact (smul_right_injective Mat (by norm_num : (2 : ℂ) ≠ 0)) htwo

private theorem sum_last_first {V : Type*} [AddCommMonoid V]
    (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → V) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ l, ∑ i, ∑ j, ∑ k, f i j k l := by
  conv_lhs =>
    arg 2; intro i
    arg 2; intro j
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; intro i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- An algebraic Riemann tensor contracts four original positive Clifford factors
into twice its scalar contraction, with the original curvature argument order. -/
theorem symbol_riemann_contraction (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hfirst : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hpair : ∀ i j k l, R i j k l = R k l i j)
    (hcyc : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) :
    (∑ i, ∑ j, ∑ k, ∑ l, (R i j k l : ℂ) • (γ i * γ j * γ k * γ l)) =
      ((2 * ∑ i, ∑ j, R i j j i : ℝ) : ℂ) • (1 : Mat) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun i l => ∑ j, R i j j l
  have hA : A.transpose = A := by
    ext i l
    change (∑ j, R l j j i) = ∑ j, R i j j l
    apply Finset.sum_congr rfl
    intro j _
    rw [hpair l j j i, hfirst j i l j, hlast i j l j, neg_neg]
  have heq (l : Fin 4) :
      (∑ i, ∑ j, ∑ k, (R i j k l : ℂ) • (γ i * γ j * γ k * γ l)) =
        (2 : ℂ) • ∑ i, ∑ j, (R i j j l : ℂ) • (γ i * γ l) := by
    have h := congrArg (fun B : Mat => B * γ l)
      (symbol_triple_contraction (fun i j k => R i j k l)
        (fun i j k => hfirst i j k l) (fun i j k => hcyc i j k l))
    simpa only [Finset.sum_mul, smul_mul_assoc] using h
  rw [sum_last_first]
  simp only [heq, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hc : (∑ i, ∑ l, ∑ j, (R i j j l : ℂ) • (γ i * γ l)) =
      ∑ i, ∑ l, (A i l : ℂ) • (γ i * γ l) := by
    simp only [A, Complex.ofReal_sum, Finset.sum_smul]
  rw [hc, symbol_pair_contraction A hA, smul_smul]
  simp only [A, Matrix.trace, Matrix.diag, Complex.ofReal_mul, Complex.ofReal_ofNat]

end Smoothability.PositiveCliffordQuaternionic
