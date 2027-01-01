/-
Authors: Yury Kudryashov
Coauthors: Jack McCarthy
-/
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.WellFounded
import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-! Original increasing-index carrier and uniqueness of its ordered enumerations. -/

namespace Equiv.Perm

variable {k n : ℕ}

noncomputable instance instFintypeOrderEmbeddingFinDifferentialGeometry :
    Fintype (Fin k ↪o Fin n) :=
  Fintype.ofEquiv _
    (Set.powersetCard.ofFinEmbEquiv
      (I := Fin n) (n := k)).symm

theorem orderEmb_eq_of_range_eq
    {I J : Fin k ↪o Fin n}
    (h : Set.range (⇑I) = Set.range (⇑J)) : I = J :=
  DFunLike.ext'
    ((I.strictMono.range_inj_of_wellFoundedLT J.strictMono).mp h)

theorem orderEmb_ne_comp_perm
    {I J : Fin k ↪o Fin n} (hIJ : I ≠ J)
    (σ : Equiv.Perm (Fin k)) :
    (⇑I : Fin k → Fin n) ≠ ⇑J ∘ ⇑σ := by
  intro heq; apply hIJ; apply orderEmb_eq_of_range_eq
  rw [heq, Set.range_comp,
    Equiv.range_eq_univ, Set.image_univ]

end Equiv.Perm
