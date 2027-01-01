/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu local resolution criteria.
-/
import LocalKltInputs

/-! # Identifying the given discrepancies without reindexing a cycle -/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X]
  {δ : Type*} [Fintype δ]

private theorem closed_equations [JacobsonSpace X] (v : X → ℤ)
    (h : ∀ x : X, IsClosed {x} → ∃ d, LocalEquation v x d) (x : X) :
    ∃ d, LocalEquation v x d := by
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
    (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed
  obtain ⟨d, hd, U, hU, hlocal⟩ := h y hc
  exact ⟨d, hd, U, (specializes_iff_mem_closure.mpr hy).mem_open U.isOpen hU, hlocal⟩

private theorem cleared_order {m : ℕ} (hm : 0 < m) (A B : ℤ) :
    (1 - (m : ℤ) ≤ (m : ℤ) * A - B ↔ -1 < (A : ℝ) - (B : ℝ) / m) ∧
    (((m : ℤ) * A - B : ℤ) : ℝ) / m = (A : ℝ) - (B : ℝ) / m := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have eq : (((m : ℤ) * A - B : ℤ) : ℝ) / m = (A : ℝ) - (B : ℝ) / m := by
    push_cast
    field_simp
  refine ⟨?_, eq⟩
  rw [← eq, lt_div_iff₀ hp, neg_one_mul]
  have cast : (-(m : ℝ) < (((m : ℤ) * A - B : ℤ) : ℝ)) ↔
      -(m : ℤ) < (m : ℤ) * A - B := by exact_mod_cast Iff.rfl
  rw [cast]
  omega

variable [CompactSpace M] [CompactSpace X]

/-- Closed-center local equations plus one signed integer test per component
are equivalent to the full cycle equality with the specified coefficients. -/
theorem local_klt (p : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType s] [LocallyOfFiniteType (p ≫ s)] (z : δ → M) (m n : ℕ) :
    LocalKlt p s z m n := by
  intro res hz hn e he
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q ℓ α
  have := LocallyOfFiniteType.jacobsonSpace s
  constructor
  · rintro ⟨hℓ, hc, orders⟩
    have eqs := closed_equations (multipleOrders ℓ Q) hc
    have loose (i : δ) : ∃ d, LocalEquation (multipleOrders ℓ Q) (p (z i)) d ∧
        -1 < (frameOrder e Q (z i) : ℝ) - (Scheme.ord (e d) (z i) : ℝ) / ℓ := by
      obtain ⟨d, hd, hbound, _⟩ := orders i
      exact ⟨d, hd, (cleared_order hℓ _ _).1.mp hbound⟩
    obtain ⟨KX, KM, P, α', hX, hM, hl, hp, pos, cycle⟩ :=
      (local_order_test s res hz hn e he ℓ hℓ Q).mp ⟨eqs, loose⟩
    have same : α' = α := by
      have hp' := hp
      rw [multiple_orders_eq s hn ℓ Q KX hX] at hp'
      funext i
      obtain ⟨d, hd, _, hi⟩ := orders i
      rw [exceptional_coefficient res.distinct cycle i,
        frame_at_exceptional hM res.parameters i (hz i), hp'.2 _ _ hd, hi,
        (cleared_order hℓ _ _).2]
    subst α'
    exact ⟨hℓ, KX, KM, P, hX, hM, hl, hp, pos, cycle⟩
  rintro ⟨hℓ, KX, KM, P, hX, hM, hl, hp, pos, cycle⟩
  rw [multiple_orders_eq s hn ℓ Q KX hX] at hl hp
  refine ⟨hℓ, fun x _ => hl x, fun i => ?_⟩
  obtain ⟨d, hd⟩ := hl (p (z i))
  have hi := exceptional_coefficient res.distinct cycle i
  rw [frame_at_exceptional hM res.parameters i (hz i), hp.2 _ _ hd] at hi
  refine ⟨d, hd, (cleared_order hℓ _ _).1.mpr ?_, hi.trans (cleared_order hℓ _ _).2.symm⟩
  rw [← hi]
  exact pos i

end MMPCheck.Projective
end
