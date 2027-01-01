import Continuation.DeterminantThom.Calibration.SmoothSimplex
import Mathlib.Tactic

/-! Exact original coefficient-map producer slices; source-only stage, not compiled. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

/-- The simplicial identity for `succAbove`: for `i ≤ j`,
`δ_{j+1} ∘ δ_i = δ_i ∘ δ_j` on indices. -/
theorem succAbove_succ_succAbove {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) (m : Fin n) :
    j.succ.succAbove (i.succAbove m) = i.castSucc.succAbove (j.succAbove m) := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases m with ⟨m, hm⟩
  apply Fin.ext
  dsimp [Fin.succAbove]
  split_ifs <;> simp_all
  all_goals omega

/-- Inserting two entries commutes in the cosimplicial way. -/
theorem insertNth_succ_insertNth {n : ℕ} {α : Type*} {i j : Fin (n + 1)} (h : i ≤ j)
    (a b : α) (p : Fin n → α) :
    (Fin.insertNth j.succ b (Fin.insertNth i a p : Fin (n + 1) → α) : Fin (n + 2) → α) =
      Fin.insertNth i.castSucc a (Fin.insertNth j b p : Fin (n + 1) → α) := by
  funext m
  rcases Fin.eq_self_or_eq_succAbove j.succ m with rfl | ⟨m, rfl⟩
  · rw [Fin.insertNth_apply_same, ← Fin.succAbove_castSucc_of_le _ _ h,
      Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · rw [Fin.insertNth_apply_succAbove]
    rcases Fin.eq_self_or_eq_succAbove i m with rfl | ⟨m, rfl⟩
    · rw [Fin.insertNth_apply_same, Fin.succAbove_succ_of_le _ _ h, Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove, succAbove_succ_succAbove h,
        Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- Barycentric coordinates of a point of `ℝ^k`: prepend `1 - ∑ yᵢ`. -/
private def bary {k : ℕ} (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (1 - ∑ m, y m) y

private theorem bary_injective {k : ℕ} : Function.Injective (bary (k := k)) := by
  intro a b h
  simpa [bary] using congrArg Fin.tail h

/-- In barycentric coordinates the `i`-th face map inserts a zero at position `i`. -/
private theorem bary_faceMap {k : ℕ} (i : Fin (k + 2)) (y : Fin k → ℝ) :
    bary (faceMap i y) = Fin.insertNth i 0 (bary y) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [faceMap_zero, slantCoord, Fin.insertNth_zero', Fin.insertNth_zero']
    unfold bary
    rw [Fin.sum_cons, sub_add_cancel, sub_self]
  · rw [faceMap_succ, zeroCoord]
    unfold bary
    rw [Fin.insertNth_succ_cons, Fin.sum_insertNth, zero_add]

/-- The cosimplicial identity of the affine face maps: for `i ≤ j`,
`faceMap (j + 1) ∘ faceMap i = faceMap i ∘ faceMap j` as maps `ℝ^k → ℝ^{k+2}`. -/
theorem faceMap_succ_comp_faceMap {k : ℕ} {i j : Fin (k + 2)} (h : i ≤ j) :
    (faceMap (k := k + 1) j.succ ∘ faceMap i : (Fin k → ℝ) → (Fin (k + 2) → ℝ)) =
      faceMap (k := k + 1) i.castSucc ∘ faceMap j := by
  funext y
  apply bary_injective
  rw [Function.comp_apply, Function.comp_apply, bary_faceMap, bary_faceMap, bary_faceMap,
    bary_faceMap, insertNth_succ_insertNth h]


namespace SmoothSimplex
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {k : ℕ}

/-- The face identity for smooth singular simplices: for `i ≤ j`,
`(σ.face (j + 1)).face i = (σ.face i).face j`. -/
theorem face_face (σ : SmoothSimplex I M (k + 2)) {i j : Fin (k + 2)}
    (h : i ≤ j) : (σ.face j.succ).face i = (σ.face i.castSucc).face j :=
  ext fun x => congrArg σ.1 (Subtype.ext (congrFun (faceMap_succ_comp_faceMap h) x.1))

end SmoothSimplex
end IndexTheory.DeRham
