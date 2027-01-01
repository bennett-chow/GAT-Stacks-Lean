/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Orthonormal bases adapted to finite descending filtrations

Split each successive inclusion by its orthogonal complement and combine the
resulting orthonormal bases with Mathlib's internal direct sum API. The result
also applies to a zero-dimensional space or a filtration of length zero.
-/

noncomputable section
open Module
namespace Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite descending filtration from the whole space to zero admits an
orthonormal basis whose degree-`i` vectors lie in `C i` and are perpendicular
to `C (i + 1)`. No strictness of the successive inclusions is required. -/
theorem exists_orthonormalBasis_antitone (C : ℕ → Submodule ℝ E) (hC : Antitone C) {r : ℕ}
    (h0 : C 0 = ⊤) (hr : C r = ⊥) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
      (d : Fin (finrank ℝ E) → ℕ),
      ∀ i, d i < r ∧ b i ∈ C (d i) ∧ b i ∈ (C (d i + 1))ᗮ := by
  let V : Fin r → Submodule ℝ E := fun i => (C (i + 1))ᗮ ⊓ C i
  have ho : OrthogonalFamily ℝ (fun i => V i) (fun i => (V i).subtypeₗᵢ) := by
    intro i j hij x y
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact Submodule.inner_left_of_mem_orthogonal
        (hC (by omega : i.val + 1 ≤ j.val) y.property.2) x.property.1
    · exact Submodule.inner_right_of_mem_orthogonal
        (hC (by omega : j.val + 1 ≤ i.val) x.property.2) y.property.1
  have hsup : iSup V = ⊤ := by
    have hs (i : ℕ) (hi : i ≤ r) : C i ≤ iSup V := by
      induction hi using Nat.decreasingInduction with
      | self => simp [hr]
      | of_succ i hi ih =>
        rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hC (Nat.le_succ i))]
        exact sup_le ih (le_iSup V ⟨i, hi⟩)
    exact top_unique (h0 ▸ hs 0 (Nat.zero_le r))
  have hsum : DirectSum.IsInternal V :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top V).mpr ⟨ho.independent, hsup⟩
  refine ⟨hsum.subordinateOrthonormalBasis rfl ho,
    fun i => (hsum.subordinateOrthonormalBasisIndex rfl i ho).val, ?_⟩
  intro i
  have hm := hsum.subordinateOrthonormalBasis_subordinate rfl i ho
  exact ⟨(hsum.subordinateOrthonormalBasisIndex rfl i ho).isLt, hm.2, hm.1⟩
end Submodule
