/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The Ricci quotient with one distinguished direction

In a Ricci eigenframe put K i j = R(i,j,j,i). Only symmetry of these entries
and the vanishing of the distinguished diagonal entry are needed. The repeated
eigenvalue is an assumption on row sums, not on individual sectional curvatures.
-/

noncomputable section

namespace RicciFlow.RicciMultiplicity

variable {ι : Type*} [Fintype ι]

/-- The Ricci eigenvalues in a diagonalizing orthonormal frame. -/
def ric (K : ι → ι → ℝ) (i : ι) : ℝ := ∑ j, K i j

/-- The scalar trace of the array. -/
def scalar (K : ι → ι → ℝ) : ℝ := ∑ i, ric K i

/-- The curvature contraction in the equation for squared Ricci norm. -/
def contraction (K : ι → ι → ℝ) : ℝ :=
  ∑ i, (∑ j, K i j * ric K j) * ric K i

/-- The quartic in the equation for the norm of Ricci divided by scalar curvature. -/
def defect (K : ι → ι → ℝ) : ℝ :=
  (∑ i, ric K i ^ 2) ^ 2 - scalar K * contraction K

/-- Dimension times the squared trace-free norm, without division by the dimension. -/
def spread (v : ι → ℝ) : ℝ :=
  Fintype.card ι * (∑ i, v i ^ 2) - (∑ i, v i) ^ 2

/-- Diagonal entries of the tensor (n − 1) Ric² − R Ric. -/
def adjusted (K : ι → ι → ℝ) (i : ι) : ℝ :=
  (Fintype.card ι - 1 : ℝ) * ric K i ^ 2 - scalar K * ric K i

variable {K : ι → ι → ℝ} {p : ι} {b : ℝ}

private theorem sum_one_exception (h : ∀ i, i ≠ p → ric K i = b) (f : ι → ℝ → ℝ) :
    ∑ i, f i (ric K i) = (∑ i, f i b) + (f p (ric K p) - f p b) := by
  classical
  have he (i : ι) : f i (ric K i) =
      f i b + if i = p then f i (ric K i) - f i b else 0 := by
    by_cases hi : i = p
    · simp [hi]
    · simp [hi, h i hi]
  rw [Finset.sum_congr rfl (fun i _ => he i)]
  simp [Finset.sum_add_distrib]

private theorem sum_function (h : ∀ i, i ≠ p → ric K i = b) (f : ℝ → ℝ) :
    ∑ i, f (ric K i) = f (ric K p) + (Fintype.card ι - 1 : ℝ) * f b := by
  rw [sum_one_exception h (fun _ => f)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

-- BEGIN READER contraction_eq
/-- One repeated Ricci eigenvalue determines the whole contraction from the two traces. -/
theorem contraction_eq (hs : ∀ i j, K i j = K j i) (hz : K p p = 0)
    (h : ∀ i, i ≠ p → ric K i = b) :
    contraction K = 2 * ric K p ^ 2 * b + (scalar K - 2 * ric K p) * b ^ 2 := by
  have inner (i : ι) : ∑ j, K i j * ric K j =
      ric K i * b + K i p * (ric K p - b) := by
    rw [sum_one_exception h (fun j x => K i j * x)]
    rw [← Finset.sum_mul]
    unfold ric
    ring
  have hp : ∑ i, K i p = ric K p := by
    apply Finset.sum_congr rfl
    exact fun i _ => hs i p
  unfold contraction
  rw [sum_one_exception h (fun i x => (∑ j, K i j * ric K j) * x)]
  simp only [inner, hz, zero_mul, add_zero]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp]
  unfold scalar
  ring
-- END READER contraction_eq

-- BEGIN READER defect_eq_sq
/-- No sign assumption on the eigenvalues is needed for this square. -/
theorem defect_eq_sq (hs : ∀ i j, K i j = K j i) (hz : K p p = 0)
    (h : ∀ i, i ≠ p → ric K i = b) :
    defect K = (ric K p * (ric K p - b)) ^ 2 := by
  unfold defect
  rw [contraction_eq hs hz h, sum_function h (fun x => x ^ 2)]
  unfold scalar
  rw [sum_function h (fun x => x)]
  ring
-- END READER defect_eq_sq

-- BEGIN READER spread_eq_defect
/-- An invariant expression for the square that requires no named eigenvalue. -/
theorem spread_eq_defect (hs : ∀ i j, K i j = K j i) (hz : K p p = 0)
    (h : ∀ i, i ≠ p → ric K i = b) :
    spread (adjusted K) =
      (Fintype.card ι - 1 : ℝ) * (Fintype.card ι - 2 : ℝ) ^ 2 * defect K := by
  let m := (Fintype.card ι - 1 : ℝ)
  let f (x : ℝ) := m * x ^ 2 - scalar K * x
  have hs' : scalar K = ric K p + m * b := sum_function h (fun x => x)
  unfold spread
  change (Fintype.card ι : ℝ) * (∑ i, f (ric K i) ^ 2) - (∑ i, f (ric K i)) ^ 2 = _
  rw [sum_function h (fun x => f x ^ 2), sum_function h f, defect_eq_sq hs hz h]
  unfold f
  rw [hs']
  unfold m
  ring
-- END READER spread_eq_defect

-- BEGIN READER ric_nonneg_of_defect_eq_zero
/-- At positive scalar trace, vanishing of the quartic forces nonnegative row sums. -/
theorem ric_nonneg_of_defect_eq_zero (hs : ∀ i j, K i j = K j i) (hz : K p p = 0)
    (h : ∀ i, i ≠ p → ric K i = b) (hR : 0 < scalar K) (hP : defect K = 0) (i : ι) :
    0 ≤ ric K i := by
  rw [defect_eq_sq hs hz h, sq_eq_zero_iff, mul_eq_zero, sub_eq_zero] at hP
  have hb : 0 ≤ b := by
    by_contra! hb
    apply (not_le_of_gt hR)
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : j = p
    · rw [hj]
      rcases hP with ha | ha
      · exact ha.le
      · exact ha.le.trans hb.le
    · exact (h j hj).le.trans hb.le
  by_cases hi : i = p
  · rw [hi]
    rcases hP with ha | ha
    · exact ha.ge
    · exact hb.trans ha.ge
  · exact hb.trans (h i hi).ge
-- END READER ric_nonneg_of_defect_eq_zero

end RicciFlow.RicciMultiplicity
