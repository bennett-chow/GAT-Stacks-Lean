/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import Zariski
import AffineDomainConnected

/-! # Ordinary preconnectedness on the over-base complex points -/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AffineComplexCoordinates AlgebraicGeometry.ProjectiveComplexPoints
open AlgebraicGeometry.ProjectiveConnectedFibers

namespace MMPCheck

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The exceptional preimage on the same ordinary topology as the
projective embedding. The preimage is the literal set of complex points. -/
theorem ordinary_exceptional_fiber {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
    (s : M ⟶ S) (r : X ⟶ S) (p : M ⟶ X) (hp : p ≫ r = s)
    (hs : HasProjectiveEmbedding s) (hr : HasProjectiveEmbedding r)
    (hpj : ProjectiveOver r p) (hb : BirationalOnDenseOpens p) (hn : NormalLocalRings X) :
    letI := ordinaryTopology s
    ∀ x : OverPoint r, (complexPointMap s r p hp ⁻¹' {x}).Nontrivial →
      _root_.IsPreconnected (complexPointMap s r p hp ⁻¹' {x}) :=
  exceptional_fiber_of_zariski s r zariski_fiber_preconnected p hp hs hr hpj hb hn

end MMPCheck
