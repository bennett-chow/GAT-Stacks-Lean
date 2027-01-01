/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import RootDescription
import SimpleRootConnected
import OrdinaryFiberTransfer

/-! # Reduce the ordinary fiber statement to the Zariski statement alone -/

open AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.ProjectiveConnectedFibers
open CategoryTheory Set

namespace MMPCheck

/-- Affine complex points of a domain are preconnected for the ordinary
topology attached to any of the finite presentations in the contract. -/
theorem affine_domain_preconnected : AffineDomainPreconnected :=
  affine_domain_of_root_locus simple_root_preconnected

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Keep the exact section carrier and all the algebraic hypotheses.
The remaining input concerns only the underlying Zariski fiber. -/
theorem exceptional_fiber_of_zariski {M X : Scheme.{0}} (s : M ⟶ S) (r : X ⟶ S)
    (hz : ZariskiFiberPreconnected)
    [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (hp : p ≫ r = s)
    (hs : HasProjectiveEmbedding s) (hr : HasProjectiveEmbedding r)
    (hpj : ProjectiveOver r p) (hb : BirationalOnDenseOpens p) (hn : NormalLocalRings X) :
    letI := ordinaryTopology s
    ∀ x : OverPoint r, (complexPointMap s r p hp ⁻¹' {x}).Nontrivial →
      _root_.IsPreconnected (complexPointMap s r p hp ⁻¹' {x}) :=
  exceptional_fiber_of_domain_and_zariski s r affine_domain_preconnected hz p hp hs hr hpj hb hn

end MMPCheck
