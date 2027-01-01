/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.Orthogonal.NestedApproximation

/-! # Dimension-uniform cardinality of separated rotations

The existing fixed nested-approximation count also bounds separated finite
families. Its constant was selected in the fixed orthogonal matrix model and
is independent of the original inner-product space.
-/

noncomputable section
open Set
namespace LinearIsometryEquiv
universe u v

/-- A separated family of rotations has cardinality strictly below the
existing dimension-and-accuracy approximation count. The actual operator
norm in the given model is used throughout. -/
theorem card_lt_nestedApproximationCount_of_separated (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {ι : Type v} [Fintype ι] (U : ι → E ≃ₗᵢ[ℝ] E)
    (hsep : ∀ i j, i ≠ j → ε ≤
      ‖(U i).toContinuousLinearEquiv.toContinuousLinearMap -
        (U j).toContinuousLinearEquiv.toContinuousLinearMap‖) :
    Fintype.card ι < nestedApproximationCount n ε := by
  classical
  by_contra hnot
  have hN : nestedApproximationCount n ε ≤ Fintype.card ι := le_of_not_gt hnot
  let f := Fintype.equivFin ι
  let S : ℕ → Set (E ≃ₗᵢ[ℝ] E) := fun k => U '' {j | (f j).val < k}
  have hS : Monotone S := by
    intro i j hij
    exact image_mono (fun _ hk => lt_of_lt_of_le hk hij)
  obtain ⟨i, hi, hnear⟩ := nested_opNorm_approximation n hε E e S hS
  let a : ι := f.symm ⟨i, hi.trans_le hN⟩
  have ha : (f a).val = i := by simp only [a, Equiv.apply_symm_apply]
  have hmem : U a ∈ S (i + 1) := mem_image_of_mem U (by
    change (f a).val < i + 1
    rw [ha]
    omega)
  obtain ⟨B, ⟨b, hb, rfl⟩, hclose⟩ := hnear (U a) hmem
  have hne : a ≠ b := by
    intro hab
    change (f b).val < i at hb
    rw [← hab, ha] at hb
    exact (lt_irrefl i) hb
  exact (not_lt_of_ge (hsep a b hne)) hclose

end LinearIsometryEquiv
