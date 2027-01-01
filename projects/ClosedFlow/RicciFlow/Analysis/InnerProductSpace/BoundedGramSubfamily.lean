/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.GramOrthonormalCombinations
import RicciFlow.Data.Fintype.PrescribedEmbedding

/-! # Gram selection from a bounded subfamily preserving the basepoint -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace Matrix

/-- The coefficient index set has a size determined only by the numerical
packing data. A specified original index is retained as index zero.
This permits later coefficient-sum error bounds independent of the
cardinality of the original family. -/
theorem PosSemidef.exists_bounded_orthonormal_combinations_subfamily
    {ι : Type*} [Fintype ι] {G : Matrix ι ι ℝ} (hG : G.PosSemidef)
    {A ℓ : ℝ} (k : ℕ) (hA : 0 < A) (hℓ : 0 < ℓ)
    (hdiag : ∀ i, G i i ≤ A ^ 2)
    (hsep : Pairwise (fun i j => ℓ ^ 2 ≤ G i i + G j j - 2 * G i j))
    (hcard : Nat.ceil ((16 * A / ℓ + 1) ^ k) < Fintype.card ι) (i₀ : ι) :
    let m := Nat.ceil ((16 * A / ℓ + 1) ^ k) + 1
    ∃ e : Fin m ↪ ι, e 0 = i₀ ∧
      ∃ a : Fin (k + 1) → Fin m → ℝ,
        (∀ l r, ∑ i, ∑ j, a l i * a r j * G (e i) (e j) = if l = r then 1 else 0) ∧
        ∀ l i, |a l i| ≤ InnerProductSpace.orthonormalCoefficientBound A ℓ (k + 1) := by
  classical
  dsimp only
  let m := Nat.ceil ((16 * A / ℓ + 1) ^ k) + 1
  have hsize : Fintype.card (Fin m) ≤ Fintype.card ι := by
    simpa only [Fintype.card_fin] using Nat.succ_le_of_lt hcard
  obtain ⟨e, he⟩ := Function.Embedding.exists_apply_eq_of_card_le hsize (0 : Fin m) i₀
  have hsep' : Pairwise (fun i j : Fin m =>
      ℓ ^ 2 ≤ G (e i) (e i) + G (e j) (e j) - 2 * G (e i) (e j)) :=
    fun _ _ hij => hsep (fun hh => hij (e.injective hh))
  have hcard' : Nat.ceil ((16 * A / ℓ + 1) ^ k) < Fintype.card (Fin m) := by
    simpa only [Fintype.card_fin] using Nat.lt_succ_self (Nat.ceil ((16 * A / ℓ + 1) ^ k))
  obtain ⟨a, ha, hab⟩ := (hG.submatrix e).exists_bounded_orthonormal_combinations
    k hA hℓ (fun i => hdiag (e i)) hsep' hcard'
  exact ⟨e, he, a, ha, hab⟩

end Matrix
