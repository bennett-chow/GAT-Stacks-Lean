/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import AffinePointAnalyticTopology

/-! Unelaborated SOURCE: actual affine and localized scheme morphism continuity. -/

noncomputable section
open CategoryTheory Topology MvPolynomial
namespace AlgebraicGeometry.AffineComplexCoordinates

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
  {nA rA nB rB : ℕ}

/-- Continuity of the literal accepted point map of an actual affine scheme morphism. -/
theorem affine_morphism_continuous
    (PA : Algebra.Presentation ℂ A (Fin nA) (Fin rA))
    (PB : Algebra.Presentation ℂ B (Fin nB) (Fin rB)) (f : B →ₐ[ℂ] A) :
    @Continuous (Point A) (Point B) (affineTopology PA) (affineTopology PB)
      (complexPointMap (Spec.algebraMap ℂ A) (Spec.algebraMap ℂ B)
        (specAlgHom f) (specAlgHom_over f)) := by
  let _ := affineTopology PA
  change Continuous[affineTopology PA,
    TopologicalSpace.induced (ofPresentation PB) (coordinateTopology PB.relation)] _
  apply continuous_induced_rng.mpr
  change Continuous[affineTopology PA,
    TopologicalSpace.induced (Subtype.val : ZeroLocus PB.relation → Fin nB → ℂ)
      inferInstance] _
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  convert evaluation_continuous PA (f (PB.val i)) using 1
  funext a
  change (ofPresentation PB (complexPointMap (Spec.algebraMap ℂ A)
    (Spec.algebraMap ℂ B) (specAlgHom f) (specAlgHom_over f) a)).1 i =
      pointAlgEquiv A a (f (PB.val i))
  rw [presentation_coordinate]
  exact AlgHom.congr_fun (pointAlgEquiv_natural f a) (PB.val i)

/-- Target principal-chart preimages are the actual source principal domain of the pullback. -/
theorem affine_target_principal_preimage (f : B →ₐ[ℂ] A) (q : B) :
    complexPointMap (Spec.algebraMap ℂ A) (Spec.algebraMap ℂ B)
        (specAlgHom f) (specAlgHom_over f) ⁻¹' principalDomain q =
      principalDomain (f q) := by
  ext a
  simp only [Set.mem_preimage, mem_principalDomain_iff, pointAlgEquiv_natural,
    AlgHom.comp_apply]

/-- Openness of those genuine target-chart preimages is derived from source evaluation. -/
theorem affine_target_principal_preimage_open
    (PA : Algebra.Presentation ℂ A (Fin nA) (Fin rA)) (f : B →ₐ[ℂ] A) (q : B) :
    letI := affineTopology PA
    IsOpen (complexPointMap (Spec.algebraMap ℂ A) (Spec.algebraMap ℂ B)
      (specAlgHom f) (specAlgHom_over f) ⁻¹' principalDomain q) := by
  rw [affine_target_principal_preimage]
  exact principalDomain_isOpen PA (f q)

/-- Identity algebra maps show the constructed affine topology is presentation independent. -/
theorem affine_identity_continuous
    (P : Algebra.Presentation ℂ A (Fin nA) (Fin rA))
    (Q : Algebra.Presentation ℂ A (Fin nB) (Fin rB)) :
    @Continuous (Point A) (Point A) (affineTopology P) (affineTopology Q) id := by
  have h := affine_morphism_continuous P Q (AlgHom.id ℂ A)
  convert h using 1
  funext a
  apply Subtype.ext
  change a.1 = a.1 ≫ specAlgHom (AlgHom.id ℂ A)
  simp [specAlgHom]

/-- No presentation-dependent competing topology is retained on the same carrier. -/
theorem affineTopology_eq
    (P : Algebra.Presentation ℂ A (Fin nA) (Fin rA))
    (Q : Algebra.Presentation ℂ A (Fin nB) (Fin rB)) : affineTopology P = affineTopology Q :=
  le_antisymm (continuous_id_iff_le.mp (affine_identity_continuous P Q))
    (continuous_id_iff_le.mp (affine_identity_continuous Q P))

section Localization

variable {T : Type} [CommRing T] [Algebra A T] [Algebra ℂ T]
  [IsScalarTower ℂ A T] (f : A) [IsLocalization.Away f T]

/-- Local continuity for an actual localization-valued scheme map on its genuine source domain. -/
theorem localized_morphism_continuous
    (PA : Algebra.Presentation ℂ A (Fin nA) (Fin rA))
    (PB : Algebra.Presentation ℂ B (Fin nB) (Fin rB)) (φ : B →ₐ[ℂ] T) :
    letI := affineTopology PA
    letI := affineTopology PB
    Continuous (fun a : principalDomain f =>
      localizedTargetPoint f φ a.1 ((mem_principalDomain_iff f a.1).mp a.2)) := by
  let _ := affineTopology PA
  change Continuous[_,
    TopologicalSpace.induced (ofPresentation PB) (coordinateTopology PB.relation)] _
  apply continuous_induced_rng.mpr
  change Continuous[_,
    TopologicalSpace.induced (Subtype.val : ZeroLocus PB.relation → Fin nB → ℂ)
      inferInstance] _
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  let sec := IsLocalization.Away.sec f (φ (PB.val i))
  convert fraction_continuous PA f sec.1 sec.2 using 1
  funext a
  change (ofPresentation PB (localizedTargetPoint f φ a.1
    ((mem_principalDomain_iff f a.1).mp a.2))).1 i =
      pointAlgEquiv A a.1 sec.1 / (pointAlgEquiv A a.1 f) ^ sec.2
  rw [presentation_coordinate]
  exact canonical_fraction_naturality f φ a.1
    ((mem_principalDomain_iff f a.1).mp a.2) (PB.val i)

end Localization
end AlgebraicGeometry.AffineComplexCoordinates
end
