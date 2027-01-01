import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-! Original model-simplex and calibrated determinant-class producer. -/


noncomputable section
open Set
namespace IndexTheory.DeRham

/-- The standard affine `k`-simplex in `ℝ^k`, with vertices `0, e₀, …, e_{k-1}`. -/
def stdSimplexAff (k : ℕ) : Set (Fin k → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Insert the value `1 - ∑ y` at coordinate `j`. -/
def slantCoord {k : ℕ} (j : Fin (k + 1)) (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.insertNth j (1 - ∑ m, y m) y

/-- Insert the value `0` at coordinate `j`. -/
def zeroCoord {k : ℕ} (j : Fin (k + 1)) (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.insertNth j 0 y

/-- The face maps of the standard simplex: `faceMap 0` is the slanted face and
`faceMap (j+1)` is the coordinate face `x_j = 0`. -/
def faceMap {k : ℕ} (i : Fin (k + 2)) : (Fin k → ℝ) → (Fin (k + 1) → ℝ) :=
  Fin.cases (slantCoord 0) (fun j => zeroCoord j) i


theorem faceMap_zero {k : ℕ} : faceMap (0 : Fin (k + 2)) = slantCoord 0 := rfl

theorem faceMap_succ {k : ℕ} (j : Fin (k + 1)) :
    faceMap (j.succ : Fin (k + 2)) = zeroCoord j := rfl


theorem insertNth_mem_stdSimplexAff_iff {k : ℕ} (j : Fin (k + 1)) (t : ℝ) (y : Fin k → ℝ) :
    (Fin.insertNth j t y : Fin (k + 1) → ℝ) ∈ stdSimplexAff (k + 1) ↔
      y ∈ stdSimplexAff k ∧ t ∈ Icc 0 (1 - ∑ m, y m) := by
  simp only [stdSimplexAff, mem_ofPred_eq, mem_Icc, Fin.forall_iff_succAbove j,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.sum_insertNth]
  constructor
  · rintro ⟨⟨ht, hy⟩, hs⟩
    exact ⟨⟨hy, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hy, -⟩, ht, hs⟩
    exact ⟨⟨ht, hy⟩, by linarith⟩



theorem slantCoord_mem_stdSimplexAff {k : ℕ} (j : Fin (k + 1)) {y : Fin k → ℝ}
    (hy : y ∈ stdSimplexAff k) : slantCoord j y ∈ stdSimplexAff (k + 1) :=
  (insertNth_mem_stdSimplexAff_iff j _ y).2 ⟨hy, sub_nonneg.2 hy.2, le_rfl⟩

theorem zeroCoord_mem_stdSimplexAff {k : ℕ} (j : Fin (k + 1)) {y : Fin k → ℝ}
    (hy : y ∈ stdSimplexAff k) : zeroCoord j y ∈ stdSimplexAff (k + 1) :=
  (insertNth_mem_stdSimplexAff_iff j _ y).2 ⟨hy, le_rfl, sub_nonneg.2 hy.2⟩

end IndexTheory.DeRham
