/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming point hypotheses.
-/
import OrdinaryFiberTransfer
import AffineDomainConnected

/-! # Connectedness of the original complex point carrier -/

open Set AlgebraicGeometry
open AlgebraicGeometry.AffineComplexCoordinates AlgebraicGeometry.ProjectiveComplexPoints
open CategoryTheory

namespace MMPCheck

/-- The same affine result used on closed fibers also supplies the connected
space instance on the whole original model. A closed point supplies nonemptiness. -/
theorem original_connected {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (hs : HasProjectiveEmbedding s) :
    letI := ordinaryTopology s
    ConnectedSpace (OverPoint s) := by
  let := ordinaryTopology s
  have := embedding_finite_type s hs
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (univ_nonempty (α := X))
    isOpen_univ.isLocallyClosed
  have h := ordinary_preconnected_closed s affine_domain_preconnected univ
    isClosed_univ isPreconnected_univ
  rw [preimage_univ] at h
  have : PreconnectedSpace (OverPoint s) := ⟨h⟩
  exact { toNonempty := ⟨(pointEquivClosedPoint s).symm ⟨x, hx⟩⟩ }

end MMPCheck
