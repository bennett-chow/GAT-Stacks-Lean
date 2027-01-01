import Continuation.SignatureSmoothSubdivision.AffineVertices

/-! Consecutive vertex inclusions on the original closed smooth simplex. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

theorem cons_apply_val {n : ℕ} (x : ℝ) (w : Fin n → ℝ) (k : Fin (n + 1)) :
    (Fin.cons x w : Fin (n + 1) → ℝ) k =
      if h : (k : ℕ) = 0 then x else w ⟨k - 1, by have := k.isLt; omega⟩ := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.cons_succ]

theorem baryCoord_apply {a : ℕ} (y : Fin a → ℝ) (k : Fin (a + 1)) :
    baryCoord y k =
      if h : (k : ℕ) = 0 then 1 - ∑ i, y i else y ⟨k - 1, by have := k.isLt; omega⟩ :=
  cons_apply_val _ _ k

/-- Shift a vector of barycentric coordinates by `s` places (padding with zeros). -/
def shiftTo (s : ℕ) {A B : ℕ} (w : Fin A → ℝ) : Fin B → ℝ :=
  fun m => if h : s ≤ (m : ℕ) ∧ (m : ℕ) - s < A then w ⟨m - s, h.2⟩ else 0

theorem sum_shiftTo (s : ℕ) {A B : ℕ} (w : Fin A → ℝ) (h : s + A ≤ B) :
    ∑ m, (shiftTo s w : Fin B → ℝ) m = ∑ i, w i := by
  symm
  refine Fintype.sum_of_injective (fun i : Fin A => (⟨s + i, by omega⟩ : Fin B)) ?_ _ _ ?_ ?_
  · intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simp only at this
    omega
  · intro m hm
    simp only [shiftTo]
    rw [dite_eq_right]
    rintro ⟨h1, h2⟩
    exact hm ⟨⟨m - s, h2⟩, Fin.ext (by simp only; omega)⟩
  · intro i
    simp only [shiftTo]
    rw [dite_eq_left ⟨by omega, by omega⟩]
    congr 1
    apply Fin.ext
    simp

/-- The affine map `ℝ^a → ℝ^N` sending the vertex `v_m` of the standard `a`-simplex to the
vertex `v_{s+m}` of the standard `N`-simplex (for `s + a ≤ N`). -/
def vertexShift (s : ℕ) {a N : ℕ} (y : Fin a → ℝ) : Fin N → ℝ :=
  fun m => shiftTo s (baryCoord y) m.succ

theorem baryCoord_vertexShift (s : ℕ) {a N : ℕ} (h : s + a ≤ N) (y : Fin a → ℝ) :
    baryCoord (vertexShift s y : Fin N → ℝ) = shiftTo s (baryCoord y) :=
  baryCoord_eq_of _ _ (by rw [sum_shiftTo s _ (by omega), sum_baryCoord]) fun _ => rfl

theorem contDiff_vertexShift (s : ℕ) {a N : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (vertexShift s : (Fin a → ℝ) → (Fin N → ℝ)) := by
  refine contDiff_pi.2 fun m => ?_
  simp only [vertexShift, shiftTo]
  split_ifs with h
  · exact contDiff_pi.1 baryCoord_contDiff _
  · exact contDiff_const

theorem mem_stdSimplexAff_iff_baryCoord {N : ℕ} (x : Fin N → ℝ) :
    x ∈ stdSimplexAff N ↔ ∀ m, 0 ≤ baryCoord x m := by
  constructor
  · rintro ⟨h0, h1⟩ m
    rw [baryCoord_apply]
    split_ifs
    · linarith
    · exact h0 _
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.succ
      rwa [baryCoord, Fin.cons_succ] at this
    · have := h 0
      rw [baryCoord, Fin.cons_zero] at this
      linarith

/-- The vertex shift maps the standard `a`-simplex into the standard `N`-simplex when
`s + a ≤ N`. -/
theorem vertexShift_mapsTo (s : ℕ) {a N : ℕ} (h : s + a ≤ N) :
    Set.MapsTo (vertexShift s : (Fin a → ℝ) → (Fin N → ℝ)) (stdSimplexAff a)
      (stdSimplexAff N) := by
  intro y hy
  rw [mem_stdSimplexAff_iff_baryCoord] at hy ⊢
  rw [baryCoord_vertexShift s h]
  intro m
  simp only [shiftTo]
  split_ifs
  · exact hy _
  · exact le_rfl

end IndexTheory.DeRham
