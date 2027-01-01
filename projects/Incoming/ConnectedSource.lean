/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted private check for the Chow–Lu incoming theorem.
-/
import AffineDomainConnected

/-! # Connectedness of nonempty Zariski opens in the ordinary complex topology

The transfer for closed subsets also works for the entire scheme. A closed
point exists by the Jacobson property and gives an actual complex point.
-/

open AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.ProjectiveConnectedFibers
open CategoryTheory Set

namespace MMPCheck

/-- No properness assumption is needed on an open subvariety. -/
theorem ordinary_connected_finite_type {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s] :
    letI := ordinaryTopology s
    ConnectedSpace (OverPoint s) := by
  let := ordinaryTopology s
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  have hc := ordinary_preconnected_closed s affine_domain_preconnected
    Set.univ isClosed_univ isPreconnected_univ
  rw [Set.preimage_univ] at hc
  exact connectedSpace_iff_univ.mpr ⟨⟨(pointEquivClosedPoint s).symm ⟨x, hx⟩, trivial⟩, hc⟩

/-- Inclusion of an algebraic open is continuous for the two ordinary topologies.
Every affine chart on the open also occurs in the ambient final topology. -/
theorem ordinary_open_inclusion {U X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ))
    (j : U ⟶ X) [IsOpenImmersion j] :
    @Continuous _ _ (ordinaryTopology (j ≫ s)) (ordinaryTopology s)
      (complexPointMap (j ≫ s) s j rfl) := by
  apply continuous_sSup_dom.mpr
  rintro t ⟨A, c, ht⟩
  let := c.toAlgebra
  obtain ⟨n, r, P, k, hk, _, rfl⟩ := ht
  apply continuous_coinduced_dom.mpr
  have h : (k ≫ j) ≫ s = Spec.algebraMap ℂ A := (Category.assoc k j s).trans hk
  have e : complexPointMap (j ≫ s) s j rfl ∘ coverPointMap (j ≫ s) k hk =
      coverPointMap s (k ≫ j) h := by
    ext1 a
    exact Subtype.ext (Category.assoc a.val k j)
  rw [e]
  exact ordinary_chart_continuous s P (k ≫ j) h

/-- The topology here is the subspace topology from the *given* ordinary point
carrier. In particular this applies to an isomorphism open on a resolution. -/
theorem ordinary_connected_open {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s] (U : X.Opens) [Nonempty U] :
    letI := ordinaryTopology s
    ConnectedSpace ↥(underlyingPoint s ⁻¹' (U : Set X)) := by
  let := ordinaryTopology s
  let := ordinaryTopology (U.ι ≫ s)
  have := ordinary_connected_finite_type (U.ι ≫ s)
  have h := isConnected_range (ordinary_open_inclusion s U.ι)
  have e : Set.range (complexPointMap (U.ι ≫ s) s U.ι rfl) =
      underlyingPoint s ⁻¹' (U : Set X) := by
    rw [← Scheme.Opens.range_ι U]
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨underlyingPoint (U.ι ≫ s) b, rfl⟩
    · intro ha
      have hr : Set.range a.val ⊆ Set.range U.ι := by
        rintro _ ⟨x, rfl⟩
        rw [show x = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
        exact ha
      have hf := IsOpenImmersion.lift_fac U.ι a.val hr
      refine ⟨⟨IsOpenImmersion.lift U.ι a.val hr, ?_⟩, Subtype.ext hf⟩
      rw [← Category.assoc, hf]
      exact a.property
  rw [e] at h
  exact isConnected_iff_connectedSpace.mp h

end MMPCheck
