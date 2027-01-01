import Continuation.DeterminantThom.Calibration.StandardSimplex

/-! # Barycentric coordinates on the standard affine simplex

Shared helpers for the cup product and the prism operator: the barycentric coordinates
`(1 - ∑ yᵢ, y₀, …, y_{k-1})` of a point of `ℝ^k` with respect to the vertices
`0, e₀, …, e_{k-1}`, and the fact that the face maps insert a zero barycentric coordinate.
-/

noncomputable section

namespace IndexTheory.DeRham

theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (l : Fin n) :
    ((p.succAbove l : Fin (n + 1)) : ℕ) = if (l : ℕ) < p then (l : ℕ) else l + 1 := by
  by_cases h : (l : ℕ) < p
  · rw [ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 h), Fin.val_castSucc]
  · rw [ite_eq_right h, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (by
      rw [Fin.val_castSucc]; omega)), Fin.val_succ]

theorem insertNth_apply_eq {n : ℕ} (p : Fin (n + 1)) (a : ℝ) (t : Fin n → ℝ) (l : Fin (n + 1)) :
    (Fin.insertNth p a t : Fin (n + 1) → ℝ) l =
      if h : (l : ℕ) < p then t ⟨l, by have := p.isLt; omega⟩ else
        if h' : (l : ℕ) = p then a else t ⟨(l : ℕ) - 1, by have := l.isLt; omega⟩ := by
  rcases Fin.eq_self_or_eq_succAbove p l with rfl | ⟨m, rfl⟩
  · rw [Fin.insertNth_apply_same, dite_eq_right (fun h => absurd h (lt_irrefl _)),
      dite_eq_left rfl]
  · rw [Fin.insertNth_apply_succAbove]
    have hv := val_succAbove p m
    by_cases h : (m : ℕ) < p
    · rw [ite_eq_left h] at hv
      rw [dite_eq_left (by omega)]
      congr 1
      exact Fin.ext hv.symm
    · rw [ite_eq_right h] at hv
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      congr 1
      exact Fin.ext (by simp only [hv]; omega)

/-- Barycentric coordinates `(1 - ∑ yᵢ, y₀, …, y_{k-1})` of a point `y` of `ℝ^k`, with respect
to the vertices `v₀ = 0, v_{j+1} = e_j` of the standard affine simplex. -/
def baryCoord {k : ℕ} (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (1 - ∑ m, y m) y

theorem baryCoord_injective {k : ℕ} : Function.Injective (baryCoord (k := k)) := by
  intro a b h
  simpa [baryCoord] using congrArg Fin.tail h

theorem sum_baryCoord {k : ℕ} (y : Fin k → ℝ) : ∑ m, baryCoord y m = 1 := by
  rw [baryCoord, Fin.sum_cons, sub_add_cancel]

theorem baryCoord_eq_of {N : ℕ} (x : Fin N → ℝ) (w : Fin (N + 1) → ℝ) (hw : ∑ m, w m = 1)
    (ht : ∀ m : Fin N, x m = w m.succ) : baryCoord x = w := by
  funext m
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨m, rfl⟩
  · rw [baryCoord, Fin.cons_zero]
    rw [Fin.sum_univ_succ] at hw
    simp only [ht]
    linarith
  · rw [baryCoord, Fin.cons_succ]
    exact ht m

/-- In barycentric coordinates the `i`-th face map inserts a zero at position `i`. -/
theorem baryCoord_faceMap {k : ℕ} (i : Fin (k + 2)) (y : Fin k → ℝ) :
    baryCoord (faceMap i y) = Fin.insertNth i 0 (baryCoord y) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [faceMap_zero, slantCoord, Fin.insertNth_zero', Fin.insertNth_zero']
    unfold baryCoord
    rw [Fin.sum_cons, sub_add_cancel, sub_self]
  · rw [faceMap_succ, zeroCoord]
    unfold baryCoord
    rw [Fin.insertNth_succ_cons, Fin.sum_insertNth, zero_add]

end IndexTheory.DeRham
