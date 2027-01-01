import Smoothability.LinearAlgebra.PositiveSpinHermitian

/-! Bivector identities for the original positive Clifford matrices. -/
noncomputable section
open scoped Matrix ComplexConjugate
namespace Smoothability.PositiveCliffordQuaternionic
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℂ

/-- The original positive Clifford anticommutator has its exact Euclidean normalization. -/
theorem symbol_mul_add_swap (v w : Fin 4 → ℝ) :
    symbol v * symbol w + symbol w * symbol v =
      ((2 * (v ⬝ᵥ w) : ℝ) : ℂ) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symbol, Fin.sum_univ_succ, dotProduct] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

/-- The commutator of one original positive bivector with a vector. -/
theorem symbol_pair_commutator (v w u : Fin 4 → ℝ) :
    symbol v * symbol w * symbol u - symbol u * symbol v * symbol w =
      ((2 * (w ⬝ᵥ u) : ℝ) : ℂ) • symbol v -
        ((2 * (v ⬝ᵥ u) : ℝ) : ℂ) • symbol w := by
  calc
    _ = symbol v * (symbol w * symbol u + symbol u * symbol w) -
        (symbol v * symbol u + symbol u * symbol v) * symbol w := by noncomm_ring
    _ = _ := by
      rw [symbol_mul_add_swap, symbol_mul_add_swap]
      simp only [mul_smul_comm, Matrix.mul_one, smul_mul_assoc, Matrix.one_mul]

private theorem sum_symbol_single (v : Fin 4 → ℝ) :
    (∑ i : Fin 4, (v i : ℂ) • symbol (Pi.single i 1)) = symbol v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symbol, Fin.sum_univ_succ] <;> ring

private theorem sum_bivector_first (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (((2 * v j : ℝ) : ℂ) • symbol (Pi.single i 1))) =
        (2 : ℂ) • symbol (A *ᵥ v) := by
  rw [← sum_symbol_single (A *ᵥ v), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_smul, ← Finset.sum_smul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The unnormalized real bivector sum acts on vectors by twice the skew part. -/
theorem symbol_bivector_commutator (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (symbol (Pi.single i 1) * symbol (Pi.single j 1))) * symbol v -
    symbol v * (∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (symbol (Pi.single i 1) * symbol (Pi.single j 1))) =
        (2 : ℂ) • symbol ((A - A.transpose) *ᵥ v) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_assoc]
  simp only [← Finset.sum_sub_distrib, ← smul_sub]
  simp only [symbol_pair_commutator, single_one_dotProduct, smul_sub, Finset.sum_sub_distrib]
  rw [sum_bivector_first]
  have hs : (∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (((2 * v i : ℝ) : ℂ) • symbol (Pi.single j 1))) =
      ∑ i : Fin 4, ∑ j : Fin 4, (A.transpose i j : ℂ) •
        (((2 * v j : ℝ) : ℂ) • symbol (Pi.single i 1)) := Finset.sum_comm
  rw [hs, sum_bivector_first, Matrix.sub_mulVec, map_sub, smul_sub]

/-- Every real bivector sum commutes with the original conjugate-linear symmetry. -/
theorem quaternionic_bivector_sum (A : Matrix (Fin 4) (Fin 4) ℝ) (ψ : Fin 4 → ℂ) :
    quaternionic ((∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (symbol (Pi.single i 1) * symbol (Pi.single j 1))) *ᵥ ψ) =
    (∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (symbol (Pi.single i 1) * symbol (Pi.single j 1))) *ᵥ quaternionic ψ := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, map_sum, quaternionic_smul,
    Complex.conj_ofReal, quaternionic_symbol_pair]

/-- A real skew coefficient gives a skew-Hermitian original bivector matrix. -/
theorem bivector_sum_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A.transpose = -A) :
    (∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (symbol (Pi.single i 1) * symbol (Pi.single j 1))).conjTranspose =
    -(∑ i : Fin 4, ∑ j : Fin 4, (A i j : ℂ) •
      (symbol (Pi.single i 1) * symbol (Pi.single j 1))) := by
  have hsk (i j : Fin 4) : A j i = -A i j := congrFun (congrFun hA i) j
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    symbol_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hsk, Complex.ofReal_neg, neg_smul]

end Smoothability.PositiveCliffordQuaternionic
