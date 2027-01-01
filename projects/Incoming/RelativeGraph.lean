/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import RelativeProjective
import GenericFiberTransfer

/-! # Comparing the two projective presentations

The coefficient map and the structure map give a map to projective
space over the base-changed target. Properness follows from properness
over the local base and separatedness of the target over this base.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k ι R : Type} [CommRing k] [CommRing R] {X : Scheme.{0}}
    (r : X ⟶ Spec (CommRingCat.of k)) (B : Spec (CommRingCat.of R) ⟶ X)
    (e : k →+* R) (he : B ≫ r = Spec.map (CommRingCat.ofHom e))

/-- Combine the projective component and base point in the relative ambient scheme. -/
def projectivePair (ι : Type) :
    Proj (homogeneousSubmodule ι R) ⟶ pullback (relativeBase ι k) r :=
  pullback.lift (coefficientProjection ι e) (relativeBase ι R ≫ B)
    (by rw [coefficientProjection_base, Category.assoc, he])

/-- Map to the base change of the relative ambient scheme. -/
def projectiveGraph (ι : Type) :
    Proj (homogeneousSubmodule ι R) ⟶ pullback (pullback.snd (relativeBase ι k) r) B :=
  pullback.lift (projectivePair r B e he ι) (relativeBase ι R) (by simp [projectivePair])

theorem projectiveGraph_proper [Finite ι] : IsProper (projectiveGraph r B e he ι) := by
  have : IsProper (relativeBase ι k) := relativeBase_proper ι k
  let g := pullback.snd (pullback.snd (relativeBase ι k) r) B
  have : IsProper (projectiveGraph r B e he ι ≫ g) := by
    rw [show projectiveGraph r B e he ι ≫ g = relativeBase ι R from pullback.lift_snd _ _ _]
    exact relativeBase_proper ι R
  exact IsProper.of_comp _ g

/-- Equality of both projections suffices to hit the given image point. -/
theorem projectivePair_lift {T : Scheme.{0}} (t : T ⟶ pullback (relativeBase ι k) r)
    (ζ : T ⟶ Proj (homogeneousSubmodule ι R))
    (h₁ : ζ ≫ coefficientProjection ι e = t ≫ pullback.fst (relativeBase ι k) r)
    (h₂ : ζ ≫ relativeBase ι R ≫ B = t ≫ pullback.snd (relativeBase ι k) r) :
    ζ ≫ projectivePair r B e he ι = t := by
  apply pullback.hom_ext
  · rw [Category.assoc, projectivePair, pullback.lift_fst, h₁]
  · rw [Category.assoc, projectivePair, pullback.lift_snd, h₂]

end MMPCheck

end
