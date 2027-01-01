import Continuation.SignatureCurvatureAlgebra.CurvatureCoordinates4
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Exact reconstruction and contractions of the original algebraic curvature tensor. -/

namespace IndexTheory.CurvatureCoordinates4

noncomputable section

open scoped BigOperators

def pairLeft : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

def pairRight : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

def twoFormValue (a : Fin 6 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, a 0, a 1, a 2],
    ![-a 0, 0, a 3, a 4],
    ![-a 1, -a 3, 0, a 5],
    ![-a 2, -a 4, -a 5, 0]]

theorem twoFormValue_pair (a : Fin 6 → ℝ) (p : Fin 6) :
    twoFormValue a (pairLeft p) (pairRight p) = a p := by
  fin_cases p <;> rfl

theorem twoFormValue_skew (a : Fin 6 → ℝ) (i j : Fin 4) :
    twoFormValue a i j = -twoFormValue a j i := by
  fin_cases i <;> fin_cases j <;> simp [twoFormValue]

theorem twoFormValue_zero (i j : Fin 4) :
    twoFormValue (fun _ => 0) i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [twoFormValue]

theorem twoFormValue_neg (a : Fin 6 → ℝ) (i j : Fin 4) :
    twoFormValue (fun p => -a p) i j = -twoFormValue a i j := by
  fin_cases i <;> fin_cases j <;> simp [twoFormValue]

theorem twoFormValue_comm (A : Fin 6 → Fin 6 → ℝ) (i j k l : Fin 4) :
    twoFormValue (fun p => twoFormValue (A p) k l) i j =
      twoFormValue (fun q => twoFormValue (fun p => A p q) i j) k l := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (twoFormValue_zero k l).symm |
      exact (twoFormValue_neg _ k l).symm

theorem sum_twoFormValue_sq (a : Fin 6 → ℝ) :
    ∑ i : Fin 4, ∑ j : Fin 4, twoFormValue a i j ^ 2 =
      2 * ∑ p : Fin 6, a p ^ 2 := by
  simp [Fin.sum_univ_succ, twoFormValue]
  ring

def tensor (c : Coefficients) (i j k l : Fin 4) : ℝ :=
  twoFormValue (fun p => twoFormValue (fun q => matrix c p q) k l) i j

theorem tensor_pair (c : Coefficients) (p q : Fin 6) :
    tensor c (pairLeft p) (pairRight p) (pairLeft q) (pairRight q) =
      matrix c p q := by
  simp only [tensor, twoFormValue_pair]

theorem matrix_symm (c : Coefficients) (p q : Fin 6) :
    matrix c p q = matrix c q p := by
  fin_cases p <;> fin_cases q <;> rfl

theorem tensor_skew_first (c : Coefficients) (i j k l : Fin 4) :
    tensor c i j k l = -tensor c j i k l :=
  twoFormValue_skew _ i j

theorem tensor_pair_swap (c : Coefficients) (i j k l : Fin 4) :
    tensor c i j k l = tensor c k l i j := by
  unfold tensor
  rw [twoFormValue_comm]
  congr 1
  funext q
  congr 1
  funext p
  exact matrix_symm c p q

theorem tensor_skew_last (c : Coefficients) (i j k l : Fin 4) :
    tensor c i j k l = -tensor c i j l k := by
  rw [tensor_pair_swap c i j k l, tensor_skew_first c k l i j,
    tensor_pair_swap c l k i j]

private theorem tensor_bianchi_0 (c : Coefficients) (j k l : Fin 4) :
    tensor c 0 j k l + tensor c j k 0 l + tensor c k 0 j l = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [tensor, twoFormValue, matrix] <;> ring

private theorem tensor_bianchi_1 (c : Coefficients) (j k l : Fin 4) :
    tensor c 1 j k l + tensor c j k 1 l + tensor c k 1 j l = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [tensor, twoFormValue, matrix] <;> ring

private theorem tensor_bianchi_2 (c : Coefficients) (j k l : Fin 4) :
    tensor c 2 j k l + tensor c j k 2 l + tensor c k 2 j l = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [tensor, twoFormValue, matrix] <;> ring

private theorem tensor_bianchi_3 (c : Coefficients) (j k l : Fin 4) :
    tensor c 3 j k l + tensor c j k 3 l + tensor c k 3 j l = 0 := by
  fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [tensor, twoFormValue, matrix] <;> ring

theorem tensor_bianchi (c : Coefficients) (i j k l : Fin 4) :
    tensor c i j k l + tensor c j k i l + tensor c k i j l = 0 := by
  fin_cases i
  · exact tensor_bianchi_0 c j k l
  · exact tensor_bianchi_1 c j k l
  · exact tensor_bianchi_2 c j k l
  · exact tensor_bianchi_3 c j k l

theorem fullTensorNormSq_eq_matrix_sum (c : Coefficients) :
    fullTensorNormSq c = 4 * ∑ p : Fin 6, ∑ q : Fin 6, matrix c p q ^ 2 := by
  simp [Fin.sum_univ_succ, matrix, fullTensorNormSq]
  ring

theorem sum_tensor_sq_last (c : Coefficients) (i j : Fin 4) :
    ∑ k : Fin 4, ∑ l : Fin 4, tensor c i j k l ^ 2 =
      2 * ∑ p : Fin 6, twoFormValue (fun q => matrix c p q) i j ^ 2 := by
  simp_rw [tensor_pair_swap c i j]
  exact sum_twoFormValue_sq _

theorem fullTensorNormSq_eq_tensor_sum (c : Coefficients) :
    fullTensorNormSq c =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        tensor c i j k l ^ 2 := by
  rw [fullTensorNormSq_eq_matrix_sum]
  simp_rw [sum_tensor_sq_last, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))
    (t := (Finset.univ : Finset (Fin 6)))]
  simp_rw [← Finset.mul_sum, sum_twoFormValue_sq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  ring

def ricciMatrix (c : Coefficients) (j l : Fin 4) : ℝ :=
  ∑ i : Fin 4, tensor c i j i l

theorem ricciMatrix_eq (c : Coefficients) :
    ricciMatrix c =
      ![![c.a00 + c.a11 + c.a22, c.a13 + c.a24, -c.a03 + c.a25, -c.a04 - c.a15],
        ![c.a13 + c.a24, c.a00 + c.a33 + c.a44, c.a01 + c.a45, c.a02 - c.a35],
        ![-c.a03 + c.a25, c.a01 + c.a45, c.a11 + c.a33 + c.a55, c.a12 + c.a34],
        ![-c.a04 - c.a15, c.a02 - c.a35, c.a12 + c.a34, c.a22 + c.a44 + c.a55]] := by
  funext j l
  fin_cases j <;> fin_cases l <;>
    simp [ricciMatrix, Fin.sum_univ_succ, tensor, twoFormValue, matrix] <;> ring

theorem ricciNormSq_eq_tensor_contraction (c : Coefficients) :
    ricciNormSq c = ∑ j : Fin 4, ∑ l : Fin 4, (∑ i : Fin 4, tensor c i j i l) ^ 2 := by
  change ricciNormSq c = ∑ j : Fin 4, ∑ l : Fin 4, ricciMatrix c j l ^ 2
  rw [ricciMatrix_eq]
  simp [Fin.sum_univ_succ, ricciNormSq]
  ring

theorem scalar_eq_tensor_contraction (c : Coefficients) :
    scalar c = ∑ j : Fin 4, ∑ i : Fin 4, tensor c i j i j := by
  change scalar c = ∑ j : Fin 4, ricciMatrix c j j
  rw [ricciMatrix_eq]
  simp [Fin.sum_univ_succ, scalar]
  ring

theorem twoFormValue_reconstruct (B : Fin 4 → Fin 4 → ℝ)
    (hskew : ∀ i j, B i j = -B j i) (i j : Fin 4) :
    twoFormValue (fun p => B (pairLeft p) (pairRight p)) i j = B i j := by
  have hdiag (a : Fin 4) : B a a = 0 := by linarith [hskew a a]
  have hneg (a b : Fin 4) : -B a b = B b a := by linarith [hskew a b]
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (hdiag _).symm | exact hneg _ _

/-- The twenty independent entries of a four-dimensional curvature array. -/
def ofTensor (B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Coefficients where
  a00 := B 0 1 0 1
  a01 := B 0 1 0 2
  a02 := B 0 1 0 3
  a03 := B 0 1 1 2
  a04 := B 0 1 1 3
  a05 := B 0 1 2 3
  a11 := B 0 2 0 2
  a12 := B 0 2 0 3
  a13 := B 0 2 1 2
  a14 := B 0 2 1 3
  a15 := B 0 2 2 3
  a22 := B 0 3 0 3
  a24 := B 0 3 1 3
  a25 := B 0 3 2 3
  a33 := B 1 2 1 2
  a34 := B 1 2 1 3
  a35 := B 1 2 2 3
  a44 := B 1 3 1 3
  a45 := B 1 3 2 3
  a55 := B 2 3 2 3

theorem matrix_ofTensor (B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hfirst : ∀ i j k l, B i j k l = -B j i k l)
    (hpair : ∀ i j k l, B i j k l = B k l i j)
    (hbianchi : ∀ i j k l, B i j k l + B j k i l + B k i j l = 0)
    (p q : Fin 6) :
    matrix (ofTensor B) p q = B (pairLeft p) (pairRight p) (pairLeft q) (pairRight q) := by
  have h23 : B 0 2 1 3 - B 0 1 2 3 = B 0 3 1 2 := by
    linarith [hbianchi 0 1 2 3, hfirst 2 0 1 3, hpair 1 2 0 3]
  have h32 : B 0 2 1 3 - B 0 1 2 3 = B 1 2 0 3 := h23.trans (hpair 0 3 1 2)
  fin_cases p <;> fin_cases q <;>
    first | rfl | exact h23 | exact h32 | exact hpair _ _ _ _

theorem tensor_ofTensor (B : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hfirst : ∀ i j k l, B i j k l = -B j i k l)
    (hlast : ∀ i j k l, B i j k l = -B i j l k)
    (hpair : ∀ i j k l, B i j k l = B k l i j)
    (hbianchi : ∀ i j k l, B i j k l + B j k i l + B k i j l = 0)
    (i j k l : Fin 4) : tensor (ofTensor B) i j k l = B i j k l := by
  unfold tensor
  simp_rw [matrix_ofTensor B hfirst hpair hbianchi]
  simp_rw [twoFormValue_reconstruct _ (hlast _ _)]
  exact twoFormValue_reconstruct (fun i j => B i j k l) (fun i j => hfirst i j k l) i j

@[simp] theorem ofTensor_tensor (c : Coefficients) : ofTensor (tensor c) = c := by
  cases c
  rfl

theorem tensor_injective : Function.Injective tensor :=
  Function.LeftInverse.injective ofTensor_tensor


end

end IndexTheory.CurvatureCoordinates4
