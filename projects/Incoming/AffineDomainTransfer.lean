/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import ZariskiClosedPieces
import ProjectiveComplexPoints

/-! # Closed-point pullback of a prime zero locus in an affine chart

Use the original #2175 carriers and ordinary topology. The only analytic
hypothesis concerns finitely presented complex domains with their affine
topology. This argument does not assign a topology to a scheme fiber.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open AlgebraicGeometry.AffineComplexCoordinates AlgebraicGeometry.ProjectiveComplexPoints

namespace MMPCheck

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The remaining analytic input, on the actual complex points of domains. -/
def AffineDomainPreconnected : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    {n r : ℕ} (P : Algebra.Presentation ℂ A (Fin n) (Fin r)),
    letI := affineTopology P
    PreconnectedSpace (Point A)

variable {M : Scheme.{0}} (s : M ⟶ S)
  {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (P : Algebra.Presentation ℂ A (Fin n) (Fin r))
  (j : Spec (CommRingCat.of A) ⟶ M) [IsOpenImmersion j]
  (hj : j ≫ s = Spec.algebraMap ℂ A)

/-- Actual underlying scheme point of an over-base complex point. -/
def underlyingPoint (a : OverPoint s) : M := a.1 (IsLocalRing.closedPoint ℂ)

/-- The coinduced topology for each chart occurs in the defining supremum. -/
theorem ordinary_chart_continuous :
    @Continuous _ _ (affineTopology P) (ordinaryTopology s) (coverPointMap s j hj) := by
  have h : TopologicalSpace.coinduced (coverPointMap s j hj) (affineTopology P) ≤
      ordinaryTopology s := by
    unfold ordinaryTopology
    apply le_sSup
    refine ⟨CommRingCat.of A, algebraMap ℂ A, ?_⟩
    rw [toAlgebra_algebraMap]
    exact ⟨n, r, P, j, hj, inferInstance, rfl⟩
  exact continuous_iff_coinduced_le.mpr h

/-- Passing to a quotient imposes precisely the zero locus of the ideal,
with no radical or reducedness assumption. -/
theorem quotient_point_range (I : Ideal A) :
    range (complexPointMap (Spec.algebraMap ℂ (A ⧸ I)) (Spec.algebraMap ℂ A)
      (specAlgHom (Ideal.Quotient.mkₐ ℂ I)) (specAlgHom_over _)) =
    {a : Point A | a.1 (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.zeroLocus (I : Set A)} := by
  have test (a : Point A) :
      a.1 (IsLocalRing.closedPoint ℂ) ∈ PrimeSpectrum.zeroLocus (I : Set A) ↔
      ∀ b ∈ I, pointAlgEquiv A a b = 0 := by
    change (∀ ⦃b : A⦄, b ∈ I → b ∈ (a.1 (IsLocalRing.closedPoint ℂ)).asIdeal) ↔ _
    constructor
    · intro h b hb
      by_contra hne
      exact ((mem_principalDomain_iff b a).mpr hne) (h hb)
    · intro h b hb
      by_contra hne
      exact ((mem_principalDomain_iff b a).mp hne) (h b hb)
  ext a
  rw [mem_ofPred_eq, test]
  constructor
  · rintro ⟨b, rfl⟩ c hc
    rw [pointAlgEquiv_natural, AlgHom.comp_apply]
    have hz : Ideal.Quotient.mkₐ ℂ I c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hc
    rw [hz, map_zero]
  · intro h
    refine ⟨(pointAlgEquiv (A ⧸ I)).symm (Ideal.Quotient.liftₐ I (pointAlgEquiv A a) h), ?_⟩
    apply (pointAlgEquiv A).injective
    rw [pointAlgEquiv_natural, Equiv.apply_symm_apply, Ideal.Quotient.liftₐ_comp]

/-- Compute the actual point image in the source before using connectedness. -/
theorem chart_quotient_range (I : Ideal A) :
    range (coverPointMap s j hj ∘
      complexPointMap (Spec.algebraMap ℂ (A ⧸ I)) (Spec.algebraMap ℂ A)
        (specAlgHom (Ideal.Quotient.mkₐ ℂ I)) (specAlgHom_over _)) =
    underlyingPoint s ⁻¹' (j '' PrimeSpectrum.zeroLocus (I : Set A)) := by
  rw [range_comp, quotient_point_range]
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.1 (IsLocalRing.closedPoint ℂ), hb, rfl⟩
  · rintro ⟨z, hz, e⟩
    have mem : a ∈ range (coverPointMap s j hj) := by
      rw [coverPointMap_range]
      exact ⟨z, e⟩
    obtain ⟨b, rfl⟩ := mem
    have he : z = b.1 (IsLocalRing.closedPoint ℂ) := j.isOpenEmbedding.injective e
    rw [he] at hz
    exact ⟨b, hz, rfl⟩

include P hj in
/-- The ordinary topology requires only continuity of this affine chart
inclusion. Neither global projective compactness nor properness is used. -/
theorem prime_piece_preconnected (h : AffineDomainPreconnected) (I : Ideal A)
    (hi : I.IsPrime) :
    letI := ordinaryTopology s
    IsPreconnected (underlyingPoint s ⁻¹' (j '' PrimeSpectrum.zeroLocus (I : Set A))) := by
  let := ordinaryTopology s
  let := affineTopology P
  have : Algebra.FinitePresentation ℂ A := P.finitePresentation_of_isFinite
  have hN : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have : Algebra.FinitePresentation ℂ (A ⧸ I) :=
    Algebra.FinitePresentation.quotient (hN.noetherian I)
  obtain ⟨m, k, ⟨Q⟩⟩ := Algebra.Presentation.exists_presentation_fin ℂ (A ⧸ I)
  let := affineTopology Q
  have : PreconnectedSpace (Point (A ⧸ I)) := h Q
  rw [← chart_quotient_range s j hj I]
  exact isPreconnected_range ((ordinary_chart_continuous s P j hj).comp
    (affine_morphism_continuous Q P (Ideal.Quotient.mkₐ ℂ I)))

end MMPCheck
end
