/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The curvature reaction in higher codimension

The file works with finite sums, real inner products and symmetric matrices.
It checks the frame estimate, weighted gap argument and assembly of the
reaction bound. The graph calculus and maximum principle application are
explained in the companion chapter.
-/

open Matrix Filter
open scoped RealInnerProductSpace

namespace RicciFlow.MeanCurvature

/-- Bound one off-diagonal term of a Gram quadratic form. -/
-- BEGIN READER reaction_pair
theorem reaction_pair (a b c : ℝ) :
    2 * (a * (b * c)) ≤ a ^ 2 * |c| + b ^ 2 * |c| := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg (sq_nonneg (a - b)) h]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a + b)) h]
-- END READER reaction_pair

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The largest absolute Gram row sum bounds the synthesis operator squared. -/
-- BEGIN READER reaction_gram
theorem reaction_gram (s : Finset ι) (v : ι → E) (a : ι → ℝ) (D : ℝ)
    (hd : ∀ i ∈ s, ∑ j ∈ s, |⟪v i, v j⟫| ≤ D) :
    ⟪∑ i ∈ s, a i • v i, ∑ i ∈ s, a i • v i⟫ ≤ D * ∑ i ∈ s, a i ^ 2 := by
  let G (i j : ι) := a i ^ 2 * |⟪v i, v j⟫|
  have bound : (∑ i ∈ s, ∑ j ∈ s, G i j) ≤ D * ∑ i ∈ s, a i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    dsimp [G]
    rw [← Finset.mul_sum, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hd i hi) (sq_nonneg _)
  have other : (∑ i ∈ s, ∑ j ∈ s, G j i) ≤ D * ∑ i ∈ s, a i ^ 2 := by
    rw [Finset.sum_comm]
    exact bound
  have aux :
      2 * ⟪∑ i ∈ s, a i • v i, ∑ i ∈ s, a i • v i⟫ ≤
      (∑ i ∈ s, ∑ j ∈ s, G i j) + ∑ i ∈ s, ∑ j ∈ s, G j i := by
    rw [sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    dsimp [G]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (v i) (v j)]
    exact reaction_pair _ _ _
  linarith
-- END READER reaction_gram

/-- The dual estimate follows by testing the synthesis operator on the
coefficients of one unit vector. -/
-- BEGIN READER reaction_frame
theorem reaction_frame (s : Finset ι) (v : ι → E) (x : E) (D : ℝ)
    (hx : ⟪x, x⟫ = 1) (hD : 0 ≤ D) (hd : ∀ i ∈ s, ∑ j ∈ s, |⟪v i, v j⟫| ≤ D) :
    ∑ i ∈ s, ⟪v i, x⟫ ^ 2 ≤ D := by
  let a (i : ι) := ⟪v i, x⟫
  let w := ∑ i ∈ s, a i • v i
  let S := ∑ i ∈ s, a i ^ 2
  have eq : ⟪w, x⟫ = S := by
    simp only [w, sum_inner, real_inner_smul_left, S, a, sq]
  have h := real_inner_mul_inner_self_le w x
  rw [eq, hx, mul_one] at h
  have hg : ⟪w,w⟫ ≤ D * S := reaction_gram s v a D hd
  change S ≤ D
  by_cases hs : 0 < S
  · exact le_of_mul_le_mul_right (h.trans hg) hs
  exact le_trans (le_of_not_gt hs) hD
-- END READER reaction_frame
/-- The unit-vector version with orthonormal columns. -/
-- BEGIN READER reaction_bessel
theorem reaction_bessel (s : Finset ι) (v : ι → E) (x : E) (hx : ⟪x, x⟫ = 1)
    (hdiag : ∀ i ∈ s, ⟪v i, v i⟫ = 1)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫ = 0) :
    ∑ i ∈ s, ⟪v i, x⟫ ^ 2 ≤ 1 := by
  classical
  refine reaction_frame s v x 1 hx zero_le_one ?_
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi, hdiag i hi, abs_one]
  exact fun j hj hji ↦ by simp [hoff i hi j hj hji.symm]
-- END READER reaction_bessel

/-- A family of difference vectors has diagonal two and off-diagonal
entries of absolute value at most one. Any subset costs at most one extra. -/
-- BEGIN READER reaction_subset
theorem reaction_subset (s : Finset ι) (v : ι → E) (x : E) (hx : ⟪x, x⟫ = 1)
    (hdiag : ∀ i ∈ s, ⟪v i, v i⟫ = 2)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |⟪v i, v j⟫| ≤ 1) :
    ∑ i ∈ s, (⟪v i, x⟫ ^ 2 - 1) ≤ 1 := by
  classical
  have bound : ∑ i ∈ s, ⟪v i, x⟫ ^ 2 ≤ s.card + (1 : ℝ) := by
    refine reaction_frame s v x _ hx (add_nonneg (Nat.cast_nonneg _) zero_le_one) ?_
    intro i hi
    calc ∑ j ∈ s, |⟪v i, v j⟫| ≤ ∑ j ∈ s, ((1 : ℝ) + if i = j then 1 else 0) := by
           apply Finset.sum_le_sum
           intro j hj
           by_cases hij : i = j
           · subst j
             rw [hdiag i hi, ite_eq_left rfl, abs_of_pos zero_lt_two]
             exact le_of_eq (one_add_one_eq_two.symm)
           · simpa [hij] using hoff i hi j hj hij
         _ = s.card + (1 : ℝ) := by simp [Finset.sum_add_distrib, hi]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith
-- END READER reaction_subset

/-- Weighted eigenvalue-gap estimate. No restriction on the trace of the
diagonal matrix is needed. Each unordered pair is used at most once. -/
-- BEGIN READER reaction_weighted
theorem reaction_weighted (s : Finset ι) (v : ι → E) (x : E) (hx : ⟪x, x⟫ = 1)
    (hdiag : ∀ i ∈ s, ⟪v i, v i⟫ = 2)
    (hoff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |⟪v i, v j⟫| ≤ 1)
    (w : ι → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ i ∈ s, w i ∈ Set.Icc 0 M) :
    ∑ i ∈ s, ⟪v i, x⟫ ^ 2 * w i ≤ (∑ i ∈ s, w i) + M := by
  classical
  let d := fun i ↦ ⟪v i, x⟫ ^ 2 - 1
  let u := s.filter fun i ↦ 0 < d i
  have us : u ⊆ s := Finset.filter_subset _ _
  have h : ∑ i ∈ u, d i ≤ 1 :=
    reaction_subset u v x hx (fun i hi ↦ hdiag i (us hi))
      (fun i hi j hj ↦ hoff i (us hi) j (us hj))
  have est : ∑ i ∈ s, d i * w i ≤ M := by
    calc ∑ i ∈ s, d i * w i ≤ ∑ i ∈ s, if 0 < d i then d i * M else 0 := by
           apply Finset.sum_le_sum
           intro i hi
           split
           · exact mul_le_mul_of_nonneg_left (hw i hi).2 (le_of_lt ‹_›)
           · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ‹_›) (hw i hi).1
         _ = (∑ i ∈ u, d i) * M := by rw [Finset.sum_mul, Finset.sum_filter]
         _ ≤ M := by simpa using mul_le_mul_of_nonneg_right h hM
  simp only [d, sub_mul, one_mul, Finset.sum_sub_distrib] at est
  linarith
-- END READER reaction_weighted
/-- Second derivative of a product of two slope entries, both zero
at the central label. The first derivative has been expanded. -/
-- BEGIN READER reaction_product
theorem reaction_product (f g v w : ℝ → ℝ) (a b x : ℝ)
    (hf : HasDerivAt f (v x) x) (hg : HasDerivAt g (w x) x)
    (hv : HasDerivAt v a x) (hw : HasDerivAt w b x)
    (hf0 : f x = 0) (hg0 : g x = 0) :
    HasDerivAt (fun t ↦ v t * g t + f t * w t) (2 * v x * w x) x := by
  convert (hv.mul hg).add (hf.mul hw) using 1
  rw [hf0, hg0]
  ring
-- END READER reaction_product

variable {n : Type*} [Fintype n]

/-- Frobenius norm squared written without a choice of norm instance on matrices. -/
-- BEGIN READER reaction_trace
theorem reaction_trace (A : Matrix n n ℝ) :
    trace (Aᵀ * A) = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  rw [Finset.sum_comm]
-- END READER reaction_trace

/-- The two quartic contractions are separated by half the squared commutator. -/
-- BEGIN READER reaction_commutator
theorem reaction_commutator (A B : Matrix n n ℝ) (ha : Aᵀ = A) (hb : Bᵀ = B) :
    trace ((A * B - B * A)ᵀ * (A * B - B * A)) =
      2 * (trace (A * A * (B * B)) - trace (A * B * (A * B))) := by
  have left : trace (B * A * (A * B)) = trace (A * A * (B * B)) := by
    rw [Matrix.mul_assoc B A (A * B), trace_mul_comm B]
    simp only [Matrix.mul_assoc]
  have right : trace (A * B * (B * A)) = trace (A * A * (B * B)) := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ A]
    simp only [Matrix.mul_assoc]
  have cyclic : trace (B * A * (B * A)) = trace (A * B * (A * B)) := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ A]
    simp only [Matrix.mul_assoc]
  rw [transpose_sub, transpose_mul, transpose_mul, ha, hb,
    sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub, left, cyclic, right]
  ring
-- END READER reaction_commutator

/-- Each off-diagonal entry of a commutator with a diagonal matrix
picks up exactly one eigenvalue gap. -/
-- BEGIN READER reaction_diagonal
theorem reaction_diagonal [DecidableEq n] (a : n → ℝ) (B : Matrix n n ℝ) (i j : n) :
    (diagonal a * B - B * diagonal a) i j = (a i - a j) * B i j := by
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  ring
-- END READER reaction_diagonal

/-- From the weight bound and weighted gap estimate for one normal direction to its quartic row. -/
-- BEGIN READER reaction_row
theorem reaction_row (s S w M C : ℝ) (hs : 0 ≤ s)
    (hw : w ≤ S - s) (hc : C ≤ s * (w + M)) :
    s ^ 2 + C ≤ s * S + s * M := by
  nlinarith [mul_le_mul_of_nonneg_left hw hs]
-- END READER reaction_row

/-- Separate a largest normal direction. Each other row is charged
at most that weight, while its own row is charged at most the sum of the others. -/
-- BEGIN READER reaction_total
theorem reaction_total (I : Finset ι) (p : ι) (hp : p ∈ I)
    (s R : ι → ℝ) (S : ℝ) (hs : ∑ i ∈ I, s i = S)
    (h₁ : R p ≤ s p * S + s p * (S - s p))
    (h₂ : ∀ i ∈ I, i ≠ p → R i ≤ s i * S + s i * s p) :
    ∑ i ∈ I, R i ≤ 3 / 2 * S ^ 2 := by
  classical
  have rest : ∑ i ∈ I.erase p, s i = S - s p := by
    have h := Finset.add_sum_erase I s hp
    linarith
  have bound : ∑ i ∈ I.erase p, R i ≤ ∑ i ∈ I.erase p, (s i * S + s i * s p) := by
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
    exact h₂ i hi' hne
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, rest] at bound
  rw [← Finset.add_sum_erase I R hp]
  nlinarith [sq_nonneg (S - 2 * s p)]
-- END READER reaction_total
/-- Combine the quartic contractions. The letters P, Q and R are the
trace of A²B², the trace of ABAB and the squared Gram contributions after
summing over the two normal indices. -/
-- BEGIN READER reaction_cancel
theorem reaction_cancel (D t l g P Q R C : ℝ)
    (time : t = 2 * D - 4 * Q)
    (space : l = 2 * D + 2 * g - 4 * P - 2 * R)
    (comm : C = 2 * (P - Q)) :
    t - l = -2 * g + 2 * (R + C) := by
  linarith
-- END READER reaction_cancel

/-- Rate at a spatial maximum, given the reaction estimate. -/
-- BEGIN READER reaction_maximum
theorem reaction_maximum (d l g R c S : ℝ)
    (evolution : d - l = -2 * g + 2 * R) (hl : l ≤ 0)
    (hg : 0 ≤ g) (hR : 2 * R ≤ c * S ^ 2) : d ≤ c * S ^ 2 := by
  linarith
-- END READER reaction_maximum

/-- The reciprocal barrier remains finite at the proposed final time.
Its derivative is strictly larger than the quadratic reaction. -/
-- BEGIN READER reaction_barrier
theorem reaction_barrier (c ε T t : ℝ) (hc : 0 < c) (he : 0 < ε) (ht : t ≤ T) :
    let z := fun s ↦ (ε + (c + ε) * (T - s))⁻¹
    0 < z t ∧ z t ≤ ε⁻¹ ∧
    HasDerivAt z ((c + ε) * z t ^ 2) t ∧
    c * z t ^ 2 < (c + ε) * z t ^ 2 := by
  intro z
  have h : ε ≤ ε + (c + ε) * (T - t) :=
    le_add_of_nonneg_right (mul_nonneg (add_pos hc he).le (sub_nonneg.mpr ht))
  have hp : 0 < z t := inv_pos.mpr (he.trans_le h)
  refine ⟨hp, inv_anti₀ he h, ?_, ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ ε + (c + ε) * (T - s))
        ((c + ε) * (-1)) t :=
      (((hasDerivAt_id' t).const_sub T).const_mul (c + ε)).const_add ε
    convert hd.inv (ne_of_gt (he.trans_le h)) using 1
    simp only [z, div_eq_mul_inv, inv_pow]
    ring
  · exact mul_lt_mul_of_pos_right (lt_add_of_pos_right c he) (pow_pos hp _)
-- END READER reaction_barrier

/-- If no strict reciprocal barrier can start above the maximum,
the blow-up rate is bounded below at this particular time. -/
-- BEGIN READER reaction_rate
theorem reaction_rate (S c D : ℝ) (hc : 0 < c) (hd : 0 < D)
    (h : ∀ ε : ℝ, 0 < ε → (ε + (c + ε) * D)⁻¹ ≤ S) :
    (c * D)⁻¹ ≤ S := by
  have hp : c * D ≠ 0 := (mul_pos hc hd).ne'
  have hf : ContinuousAt (fun ε : ℝ ↦ (ε + (c + ε) * D)⁻¹) 0 := by
    apply ContinuousAt.inv₀
    · exact continuousAt_id.add ((continuousAt_const.add continuousAt_id).mul continuousAt_const)
    · simpa using hp
  have hl := hf.continuousWithinAt (s := Set.Ioi (0 : ℝ))
  have bound : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (ε + (c + ε) * D)⁻¹ ≤ S :=
    Filter.mem_of_superset self_mem_nhdsWithin (fun _ he ↦ h _ he)
  simpa using le_of_tendsto hl bound
-- END READER reaction_rate

end RicciFlow.MeanCurvature
