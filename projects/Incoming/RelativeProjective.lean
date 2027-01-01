/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import CoordinateForms
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Projective space over the local base and change of coefficients

The base morphism uses the literal inclusion of constants in degree zero.
Functoriality is checked on the affine charts, including its action on constants.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization Graded

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ι R : Type) [CommRing R]

/-- The ring map into the degree-zero part of the ordinary polynomial grading. -/
def relativeConstants : R →+* ↥(homogeneousSubmodule ι R 0) where
  toFun z := ⟨C z, isHomogeneous_C ι z⟩
  map_one' := Subtype.ext (map_one C)
  map_zero' := Subtype.ext (map_zero C)
  map_add' a b := Subtype.ext (map_add C a b)
  map_mul' a b := Subtype.ext (map_mul C a b)

/-- The base map for the ring R, specializing to the given one over ℂ. -/
def relativeBase :
    Proj (homogeneousSubmodule ι R) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (relativeConstants ι R))

theorem relativeBase_proper [Finite ι] : IsProper (relativeBase ι R) := by
  classical
  let v : ι → MvPolynomial ι R := X
  have hg : Algebra.adjoin (homogeneousSubmodule ι R 0) (Set.range v) = ⊤ := by
    let T := Algebra.adjoin (homogeneousSubmodule ι R 0) (Set.range v)
    refine top_unique fun p h => ?_
    clear h
    induction p using MvPolynomial.induction_on with
    | C c => exact T.algebraMap_mem (relativeConstants ι R c)
    | add p q hp hq => exact T.add_mem hp hq
    | mul_X p i hp => exact T.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))
  have hbij : Function.Bijective (relativeConstants ι R) := by
    constructor
    · intro a b e
      exact C_injective ι R (congrArg Subtype.val e)
    · intro a
      have h := (totalDegree_zero_iff_isHomogeneous ι).mpr a.property
      exact ⟨a.val.coeff 0, Subtype.ext (totalDegree_eq_zero_iff_eq_C.mp h).symm⟩
  have : IsIso (Spec.map (CommRingCat.ofHom (relativeConstants ι R))) :=
    isIso_SpecMap_iff.mpr hbij
  have : Algebra.FiniteType (homogeneousSubmodule ι R 0) (MvPolynomial ι R) := by
    refine ⟨(Set.finite_range v).toFinset, ?_⟩
    rwa [Set.Finite.coe_toFinset]
  unfold relativeBase
  infer_instance

variable {R} {L : Type} [CommRing L]

/-- Change coefficients, preserving each degree of the total-degree grading. -/
def polynomialCoefficients (e : R →+* L) :
    homogeneousSubmodule ι R →+*ᵍ homogeneousSubmodule ι L where
  toRingHom := MvPolynomial.map e
  map_mem {n p} h := (show p.IsHomogeneous n from h).map e

theorem coefficients_irrelevant (e : R →+* L) :
    HomogeneousIdeal.irrelevant (homogeneousSubmodule ι L) ≤
      (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R)).map
        (polynomialCoefficients ι e) := by
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι L)).toIdeal ≤
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R)).toIdeal.map
      (polynomialCoefficients ι e)
  rw [← vars_eq_irrelevant]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hX : X i ∈ (HomogeneousIdeal.irrelevant (homogeneousSubmodule ι R)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ zero_lt_one (isHomogeneous_X R i)
  have hmap := Ideal.mem_map_of_mem (polynomialCoefficients ι e) hX
  change MvPolynomial.map e (X i) ∈ _ at hmap
  rw [MvPolynomial.map_X] at hmap
  exact hmap

def coefficientProjection (e : R →+* L) :
    Proj (homogeneousSubmodule ι L) ⟶ Proj (homogeneousSubmodule ι R) :=
  Proj.map (polynomialCoefficients ι e) (coefficients_irrelevant ι e)

/-- The two ways of mapping projective space to the smaller base coincide. -/
theorem coefficientProjection_base (e : R →+* L) :
    coefficientProjection ι e ≫ relativeBase ι R =
      relativeBase ι L ≫ Spec.map (CommRingCat.ofHom e) := by
  let f := polynomialCoefficients ι e
  have hf := coefficients_irrelevant ι e
  have equiv (i : ℕ) (hi : 0 < i) (x : MvPolynomial ι R)
      (hx : x ∈ homogeneousSubmodule ι R i) :
      Proj.awayι (homogeneousSubmodule ι L) (f x) (f.map_mem hx) hi ≫
        Proj.map f hf ≫ relativeBase ι R =
      Proj.awayι (homogeneousSubmodule ι L) (f x) (f.map_mem hx) hi ≫
        relativeBase ι L ≫ Spec.map (CommRingCat.ofHom e) := by
    unfold relativeBase
    rw [Proj.awayι_comp_map_assoc f hf hi x hx, Category.assoc,
      Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc]
    simp only [← Spec.map_comp]
    congr 1
    ext r
    let D : Submonoid.powers (f x) := ⟨f 1, by rw [map_one]; exact one_mem _⟩
    have hD : D = 1 := Subtype.ext (map_one f)
    change Localization.mk (MvPolynomial.map e (C r)) D = Localization.mk (C (e r)) 1
    rw [MvPolynomial.map_C, hD]
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  exact equiv _ s.1.2 _ s.2.2

end MMPCheck

end
