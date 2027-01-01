/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted selection of a nonzero rational volume form.
-/
import RationalRank
import TopFrame

/-! # A nonzero rational top form for the given structure morphism

The wedge of a rational basis pairs to one with its determinant.
The basis belongs to the cotangent space for the given complex scalars.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

/-- The rational top-form test can always be instantiated. -/
theorem nonzero_rational_top {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (n : ℕ) (hd : Order.krullDim X = n) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∃ ω : ⋀[X.functionField]^n (KaehlerDifferential ℂ X.functionField), ω ≠ 0 := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  obtain ⟨B⟩ : Nonempty (Module.Basis (Fin n) X.functionField
      (KaehlerDifferential ℂ X.functionField)) := (rational_frame s n hd).2
  refine ⟨exteriorPower.ιMulti X.functionField n B, ?_⟩
  intro he
  have h := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti B.det B
  rw [he, map_zero, B.det_self] at h
  exact zero_ne_one h

end MMPCheck.Projective
end
