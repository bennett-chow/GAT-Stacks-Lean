/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Unique factorization through an explicit abelian quotient -/

namespace MonoidHom

/-- An onto abelian quotient with precisely the commutator kernel has the
universal factorization property, with the specified quotient map. -/
theorem existsUnique_factor_of_ker_eq_commutator
    {G A B : Type*} [Group G] [CommGroup A] [CommGroup B]
    (χ : G →* A) (hχ : Function.Surjective χ) (hker : χ.ker = commutator G)
    (f : G →* B) : ∃! ψ : A →* B, ψ.comp χ = f := by
  let e : Abelianization G ≃* A := QuotientGroup.liftEquiv _ hχ hker.symm
  have he (g : G) : e (Abelianization.of g) = χ g := rfl
  refine ⟨(Abelianization.lift f).comp e.symm.toMonoidHom, ?_, ?_⟩
  · ext g
    change Abelianization.lift f (e.symm (χ g)) = f g
    rw [← he, e.symm_apply_apply, Abelianization.lift_apply_of]
  · intro ψ hψ
    ext a
    obtain ⟨g, rfl⟩ := hχ a
    change ψ (χ g) = Abelianization.lift f (e.symm (χ g))
    rw [← he, e.symm_apply_apply, Abelianization.lift_apply_of, he]
    exact DFunLike.congr_fun hψ g

end MonoidHom
