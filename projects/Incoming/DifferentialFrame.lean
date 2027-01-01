/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted construction of the rational frame in the incoming scalar comparison.
-/
import ResolutionDimension
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # A rational differential frame of the prescribed dimension

Use a transcendence basis, then extend its polynomial differentials by
localization and the separable algebraic field extension. All field actions
are the ones obtained from the structure morphism in the incoming proof.
-/

open AlgebraicGeometry CategoryTheory DifferentialGeometry.PDE.RicciFlow
open private height_dimension from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
open scoped IntermediateField.algebraAdjoinAdjoin

namespace MMPCheck.Projective

private theorem basis_on_polynomial_copy {ι A : Type} [CommRing A] [Algebra ℂ A]
    (e : MvPolynomial ι ℂ ≃ₐ[ℂ] A) :
    Nonempty (Module.Basis ι A (KaehlerDifferential ℂ A)) := by
  let P := MvPolynomial ι ℂ
  let : Algebra P A := e.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower ℂ P A := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
  have hb : Function.Bijective (algebraMap P A) := e.bijective
  have : Algebra.FormallyEtale P A := by
    rw [Algebra.FormallyEtale.iff_of_surjective hb.2,
      (RingHom.injective_iff_ker_eq_bot _).mp hb.1]
    change (⊥ : Ideal P) * ⊥ = ⊥
    simp
  exact ⟨((KaehlerDifferential.mvPolynomialBasis ℂ ι).baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ P A)⟩

/-- In characteristic zero the differentials of a transcendence basis
give a basis of the rational differentials. No resolution is needed. -/
theorem differential_basis {K : Type} [Field K] [Algebra ℂ K] (d : ℕ)
    (hd : Algebra.trdeg ℂ K = d) :
    Nonempty (Module.Basis (Fin d) K (KaehlerDifferential ℂ K)) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℂ K
  let S := Algebra.adjoin ℂ (Set.range ((↑) : s → K))
  let L := IntermediateField.adjoin ℂ (Set.range ((↑) : s → K))
  obtain ⟨b⟩ := basis_on_polynomial_copy hs.1.aevalEquiv
  have : Algebra.FormallyEtale S L := .of_isLocalization (nonZeroDivisors _)
  have : Algebra.IsAlgebraic L K := hs.isAlgebraic_field
  have : Algebra.FormallyEtale L K := .of_isSeparable _ _
  have : Algebra.FormallyEtale S K := .comp S L K
  have he : Cardinal.mk s = Cardinal.mk (Fin d) := by
    rw [hs.cardinalMk_eq_trdeg, hd]
    simp
  obtain ⟨e⟩ := Cardinal.eq.mp he
  exact ⟨((b.baseChange K).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ S K)).reindex e⟩

/-- Supply both the height clause and a differential frame for the field
in the original Cartier and discrepancy tests. -/
theorem rational_frame {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (n : ℕ) (hd : Order.krullDim X = n) :
    nativeDiscPointHeight s n ∧
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
    Nonempty (Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField)) := by
  obtain ⟨k, hk⟩ := finite_height_of_finite_type s
  have heq : k = n := by exact_mod_cast (height_dimension s k hk).symm.trans hd
  subst k
  refine ⟨hk, ?_⟩
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
  exact differential_basis n hk

end MMPCheck.Projective
