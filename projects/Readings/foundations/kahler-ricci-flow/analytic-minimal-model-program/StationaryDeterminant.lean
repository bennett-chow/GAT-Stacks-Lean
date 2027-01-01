/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StationaryCurve
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Second variation of the determinant in normal coordinates

Only the identity permutation can contribute. Deleting one factor from
a nonidentity permutation still leaves an off-diagonal entry.
-/

open Equiv

namespace Matrix

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [NormedCommRing A] [NormedAlgebra ℝ A]

omit [NormedAlgebra ℝ A] in
private theorem erase_off_diagonal {σ : Perm ι} (hne : σ ≠ 1) (i : ι) :
    (∏ j ∈ Finset.univ.erase i, (1 : Matrix ι ι A) (σ j) j) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
    by_contra! e
    exact hne (Equiv.ext e)
  by_cases h : k = i
  · subst k
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩) ?_
    exact one_apply_ne (fun e => hk (σ.injective e))
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
      (one_apply_ne hk)

/-- If a matrix curve starts at the identity with zero velocity, the
determinant is stationary and its second derivative is the trace of the
entrywise second derivatives. No positivity is needed. -/
theorem stationary_det {G : ℝ → Matrix ι ι A} {B : Matrix ι ι A} (h0 : G 0 = 1)
    (hc : ∀ i j, HasStationarySecond (fun t => G t i j) (B i j)) :
    HasStationarySecond (fun t => (G t).det) B.trace := by
  let term (σ : Perm ι) (t : ℝ) := ((Perm.sign σ : ℤ) : A) * ∏ i, G t (σ i) i
  let second (σ : Perm ι) :=
    ((Perm.sign σ : ℤ) : A) * ∑ i, (∏ j ∈ Finset.univ.erase i, G 0 (σ j) j) * B (σ i) i
  have jet (σ : Perm ι) : HasStationarySecond (term σ) (second σ) :=
    (HasStationarySecond.prod (s := Finset.univ) fun i _ => hc (σ i) i).const_mul _
  have value : ∑ σ, second σ = B.trace := by
    rw [Finset.sum_eq_single (1 : Perm ι)]
    · have diag (i : ι) :
          (∏ j ∈ Finset.univ.erase i, G 0 j j) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        rw [h0, one_apply_eq]
      simp only [second, map_one, Units.val_one, Int.cast_one, one_mul, Perm.one_apply,
        Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [diag, one_mul]
    · intro σ _ hσ
      simp [second, h0, erase_off_diagonal hσ]
    · simp
  have eq : (fun t => (G t).det) = (fun t => ∑ σ, term σ t) :=
    funext fun t => Matrix.det_apply' (G t)
  rw [eq, ← value]
  exact HasStationarySecond.sum fun σ _ => jet σ

end Matrix
