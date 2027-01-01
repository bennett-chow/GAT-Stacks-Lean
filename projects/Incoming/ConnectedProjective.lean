/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming point hypotheses.
-/
import ConnectedIntegral
import OriginalConnected
import RelativeProjective

/-! # The source hypotheses in the two topologies -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The closed immersion over the ground field supplies Noetherianity.
This step does not need integrality or a choice of complex charts. -/
theorem noetherian_of_projective {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (hs : HasProjectiveEmbedding s) :
    AlgebraicGeometry.IsNoetherian X := by
  have : IsProper s := by
    obtain ⟨n, i, hi, eq⟩ := hs
    have : IsProper (projectiveBase n) := relativeBase_proper (Fin (n + 1)) ℂ
    rw [← eq]
    infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace s
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian s }

/-- Use connectedness of the scheme and the domain condition on stalks
to deduce both integrality and connectedness of its ordinary points. -/
theorem connected_projective_model {X : Scheme.{0}} [ConnectedSpace X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (hs : HasProjectiveEmbedding s)
    (normal : ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsIntegral X ∧ (letI := ordinaryTopology s; ConnectedSpace (OverPoint s)) := by
  have := noetherian_of_projective s hs
  have : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x => (normal x).1
  have := integral_of_connected_domain_stalks X
  exact ⟨this, original_connected s hs⟩

end MMPCheck
