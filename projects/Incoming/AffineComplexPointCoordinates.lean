/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import OriginalComplexPointContract
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Extension.Presentation.Basic

/-!
# Finite-presentation complex point coordinates

The coordinate equivalence uses the actual finite presentation and its full kernel.
`OriginalComplexPointContract` is the imported source for
the point-map contract.
-/

noncomputable section
open CategoryTheory MvPolynomial

namespace AlgebraicGeometry.AffineComplexCoordinates

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The same literal over-Spec-C point subtype as the accepted point-map API. -/
abbrev Point (A : Type) [CommRing A] [Algebra ℂ A] :=
  {a : S ⟶ Spec (CommRingCat.of A) // a ≫ Spec.algebraMap ℂ A = 𝟙 S}

/-- The self structural map uses the actual identity complex algebra action. -/
theorem spec_self : Spec.algebraMap ℂ ℂ = 𝟙 S := by
  simp [Spec.algebraMap]

/-- Specialize the existing over-base equivalence; no new point correspondence axiom. -/
def pointAlgEquiv (A : Type) [CommRing A] [Algebra ℂ A] :
    Point A ≃ (A →ₐ[ℂ] ℂ) :=
  (Equiv.subtypeEquivRight (fun _ => by rw [spec_self])).trans
    Spec.homEquivAlgHom

/-- The inverse is the actual contravariant Spec map of the same algebra homomorphism. -/
theorem pointAlgEquiv_symm_val {A : Type} [CommRing A] [Algebra ℂ A]
    (ε : A →ₐ[ℂ] ℂ) :
    ((pointAlgEquiv A).symm ε).1 = Spec.map (CommRingCat.ofHom ε.toRingHom) := by
  rfl

/-- The actual scheme morphism associated to a complex algebra homomorphism. -/
def specAlgHom {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : B →ₐ[ℂ] A) : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B) :=
  Spec.map (CommRingCat.ofHom f.toRingHom)

/-- The structure-map equation follows from the actual scalar-commutation law. -/
theorem specAlgHom_over {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : B →ₐ[ℂ] A) :
    specAlgHom f ≫ Spec.algebraMap ℂ B = Spec.algebraMap ℂ A := by
  unfold specAlgHom Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext c
  exact f.commutes c

/-- Algebra-hom composition is literally postcomposition of the accepted point map. -/
theorem pointAlgEquiv_symm_comp {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : B →ₐ[ℂ] A) (ε : A →ₐ[ℂ] ℂ) :
    (pointAlgEquiv B).symm (ε.comp f) =
      complexPointMap (Spec.algebraMap ℂ A) (Spec.algebraMap ℂ B)
        (specAlgHom f) (specAlgHom_over f) ((pointAlgEquiv A).symm ε) := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (ε.comp f).toRingHom) =
    Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom)
  simp only [← Spec.map_comp]
  rfl

/-- Evaluation after the same actual scheme map is algebraic composition. -/
theorem pointAlgEquiv_natural {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] (f : B →ₐ[ℂ] A) (a : Point A) :
    pointAlgEquiv B
        (complexPointMap (Spec.algebraMap ℂ A) (Spec.algebraMap ℂ B)
          (specAlgHom f) (specAlgHom_over f) a) =
      (pointAlgEquiv A a).comp f := by
  have h := congrArg (pointAlgEquiv B)
    (pointAlgEquiv_symm_comp f (pointAlgEquiv A a))
  simpa using h.symm

section FinitePresentation

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}

/-- The zero locus uses all actual relations of the supplied presentation. -/
def ZeroLocus (F : Fin r → MvPolynomial (Fin n) ℂ) :=
  {z : Fin n → ℂ // ∀ j, aeval z (F j) = 0}

variable (π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
  (F : Fin r → MvPolynomial (Fin n) ℂ)
  (hker : Ideal.span (Set.range F) = RingHom.ker π)

include hker in
/-- Every relation is genuinely killed by the presentation map. -/
theorem relation_eq_zero (j : Fin r) : π (F j) = 0 := by
  have hj : F j ∈ RingHom.ker π := hker ▸ Ideal.subset_span (Set.mem_range_self j)
  exact hj

/-- Evaluation of the actual polynomial generators determines the composite homomorphism. -/
theorem comp_pi_eq_aeval (ε : A →ₐ[ℂ] ℂ) :
    ε.comp π = aeval (fun i => ε (π (X i))) :=
  MvPolynomial.aeval_unique (ε.comp π)

/-- Actual generator evaluations obey the full presentation equations. -/
def coordinatesOfHom (ε : A →ₐ[ℂ] ℂ) : ZeroLocus F :=
  ⟨fun i => ε (π (X i)), by
    intro j
    rw [← comp_pi_eq_aeval π ε]
    change ε (π (F j)) = 0
    rw [relation_eq_zero π F hker j, map_zero]⟩

include hker in
/-- Relation vanishing kills the whole kernel ideal, not just the listed polynomials. -/
theorem kernel_le_eval_kernel (z : ZeroLocus F) :
    RingHom.ker π ≤ RingHom.ker (aeval z.1 : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
  rw [← hker]
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact z.2 j

variable (hπ : Function.Surjective π)

/-- Lift coordinate evaluation through the actual quotient and first-isomorphism equivalence. -/
def homOfCoordinates (z : ZeroLocus F) : A →ₐ[ℂ] ℂ :=
  (Ideal.Quotient.liftₐ (RingHom.ker π) (aeval z.1)
    (fun _ hq => kernel_le_eval_kernel π F hker z hq)).comp
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom

/-- The produced homomorphism has the prescribed value on every polynomial, not only generators. -/
theorem homOfCoordinates_apply_pi (z : ZeroLocus F) (q : MvPolynomial (Fin n) ℂ) :
    homOfCoordinates π F hker hπ z (π q) = aeval z.1 q := by
  change (Ideal.Quotient.liftₐ (RingHom.ker π) (aeval z.1)
    (fun _ hq => kernel_le_eval_kernel π F hker z hq))
    ((Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π q)) = aeval z.1 q
  rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply hπ q]
  rfl

/-- Both inverse identities for the actual finite-presentation coordinate dictionary. -/
def homEquivZeroLocus : (A →ₐ[ℂ] ℂ) ≃ ZeroLocus F where
  toFun := coordinatesOfHom π F hker
  invFun := homOfCoordinates π F hker hπ
  left_inv ε := by
    apply (AlgHom.cancel_right hπ).mp
    apply AlgHom.ext
    intro q
    change homOfCoordinates π F hker hπ (coordinatesOfHom π F hker ε) (π q) = ε (π q)
    rw [homOfCoordinates_apply_pi]
    exact (AlgHom.congr_fun (comp_pi_eq_aeval π ε) q).symm
  right_inv z := by
    apply Subtype.ext
    funext i
    change homOfCoordinates π F hker hπ z (π (X i)) = z.1 i
    simpa only [MvPolynomial.aeval_X] using
      homOfCoordinates_apply_pi π F hker hπ z (X i)

/-- The required same-point scheme-coordinate equivalence. -/
def pointEquivZeroLocus : Point A ≃ ZeroLocus F :=
  (pointAlgEquiv A).trans (homEquivZeroLocus π F hker hπ)

/-- Exact same-point generator coordinates. -/
theorem pointEquivZeroLocus_coordinate (a : Point A) (i : Fin n) :
    (pointEquivZeroLocus π F hker hπ a).1 i =
      pointAlgEquiv A a (π (X i)) := rfl

/-- Coordinate reconstruction is the same original point, including the same base equation. -/
theorem pointEquivZeroLocus_left_inverse (a : Point A) :
    (pointEquivZeroLocus π F hker hπ).symm (pointEquivZeroLocus π F hker hπ a) = a :=
  (pointEquivZeroLocus π F hker hπ).symm_apply_apply a

/-- All coordinates are recovered in the reverse direction. -/
theorem pointEquivZeroLocus_right_inverse (z : ZeroLocus F) :
    pointEquivZeroLocus π F hker hπ ((pointEquivZeroLocus π F hker hπ).symm z) = z :=
  (pointEquivZeroLocus π F hker hπ).apply_symm_apply z

/-- The produced actual Spec point has the original identity-base condition. -/
theorem reconstructed_over_base (z : ZeroLocus F) :
    ((pointEquivZeroLocus π F hker hπ).symm z).1 ≫ Spec.algebraMap ℂ A = 𝟙 S :=
  ((pointEquivZeroLocus π F hker hπ).symm z).2

/-- The reconstructed point evaluates every polynomial in the supplied coordinates. -/
theorem reconstructed_polynomial (z : ZeroLocus F) (q : MvPolynomial (Fin n) ℂ) :
    pointAlgEquiv A ((pointEquivZeroLocus π F hker hπ).symm z) (π q) = aeval z.1 q := by
  change pointAlgEquiv A ((pointAlgEquiv A).symm
    (homOfCoordinates π F hker hπ z)) (π q) = _
  rw [Equiv.apply_symm_apply]
  exact homOfCoordinates_apply_pi π F hker hπ z q

end FinitePresentation

/-- Direct specialization to an actual pinned finite `Algebra.Presentation`. -/
def ofPresentation {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
    (P : Algebra.Presentation ℂ A (Fin n) (Fin r)) : Point A ≃ ZeroLocus P.relation :=
  pointEquivZeroLocus (aeval P.val) P.relation
    (P.span_range_relation_eq_ker.trans P.ker_eq_ker_aeval_val)
    P.aeval_val_surjective

end AlgebraicGeometry.AffineComplexCoordinates
end
