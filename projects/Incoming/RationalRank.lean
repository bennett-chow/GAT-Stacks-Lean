/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the dimension of the rational cotangent space.
-/
import DifferentialFrame
import FieldComparison

/-! # Dimension of the space of rational differentials

The structure morphism gives the scalar action used for the canonical
divisor. The rational frame supplies finiteness and the exact rank, also
in dimension zero.
-/

open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

/-- Rational differentials have rank equal to the dimension of the source. -/
theorem rational_rank {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (n : ℕ) (hd : Order.krullDim X = n) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    Module.Finite X.functionField (KaehlerDifferential ℂ X.functionField) ∧
    Module.finrank X.functionField (KaehlerDifferential ℂ X.functionField) = n := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  obtain ⟨b⟩ : Nonempty (Module.Basis (Fin n) X.functionField
      (KaehlerDifferential ℂ X.functionField)) := (rational_frame s n hd).2
  exact ⟨Module.Finite.of_basis b, (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)⟩

end MMPCheck.Projective
