/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.UnitDiagonalUniqueness
public import Mathlib.Data.Fintype.Fin

/-! # The integral signed standard form with prescribed inertia -/

public section

namespace LinearMap.BilinForm

/-- The first `p` entries are positive units and the remaining `q` are negative units. -/
@[expose]
def signedDiagonalWeights (p q : ℕ) (i : Fin (p + q)) : ℤ :=
  if (i : ℕ) < p then 1 else -1

/-- The actual integral form `I_p ⊕ -I_q`, including either empty block. -/
@[expose]
def integralSignedDiagonal (p q : ℕ) : LinearMap.BilinForm ℤ (Fin (p + q) → ℤ) :=
  integralDiagonal (signedDiagonalWeights p q)

theorem isUnit_signedDiagonalWeights (p q : ℕ) (i : Fin (p + q)) :
    IsUnit (signedDiagonalWeights p q i) := by
  unfold signedDiagonalWeights
  split_ifs <;> norm_num

@[simp]
theorem signedDiagonalWeights_pos_iff (p q : ℕ) (i : Fin (p + q)) :
    0 < signedDiagonalWeights p q i ↔ (i : ℕ) < p := by
  unfold signedDiagonalWeights
  split_ifs <;> simp_all

@[simp]
theorem signedDiagonalWeights_neg_iff (p q : ℕ) (i : Fin (p + q)) :
    signedDiagonalWeights p q i < 0 ↔ ¬(i : ℕ) < p := by
  unfold signedDiagonalWeights
  split_ifs <;> simp_all

theorem card_pos_signedDiagonalWeights (p q : ℕ) :
    (Finset.univ.filter fun i => 0 < signedDiagonalWeights p q i).card = p := by
  simp only [signedDiagonalWeights_pos_iff, Fin.card_filter_val_lt]
  omega

theorem card_neg_signedDiagonalWeights (p q : ℕ) :
    (Finset.univ.filter fun i => signedDiagonalWeights p q i < 0).card = q := by
  have h := Fintype.card_subtype_compl (fun i : Fin (p + q) => (i : ℕ) < p)
  simp only [Fintype.card_subtype, Fintype.card_fin, Fin.card_filter_val_lt] at h
  simpa only [signedDiagonalWeights_neg_iff, Nat.min_eq_right (Nat.le_add_right p q),
    Nat.add_sub_cancel_left] using h

end LinearMap.BilinForm
