/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import OrdinaryFiberTransfer
import GenericLift
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Specialize the local graph argument at the actual stalk

Use only the dense-open, finite-type and normality witnesses of the
projective contract to obtain the local algebra and the generic lift.
The remaining input concerns the fiber of a closed projective embedding
over that local base equipped with this lift.
-/

open AlgebraicGeometry CategoryTheory Limits Set
open AlgebraicGeometry.ProjectiveComplexPoints
open AlgebraicGeometry.ProjectiveConnectedFibers

namespace MMPCheck

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The displayed lift, the fraction field and the local hypotheses come
from the given dense open and the target, for each x separately. -/
theorem zariski_from_local_graph (transfer :
    ∀ {M X : Scheme.{0}} [IsIntegral X] (r : X ⟶ S) (n : ℕ)
      (j : M ⟶ pullback (projectiveBase n) r) [IsClosedImmersion j]
      (p : M ⟶ X), j ≫ pullback.snd (projectiveBase n) r = p →
      ∀ x : X, [IsNoetherianRing (X.presheaf.stalk x)] →
        [IsDomain (X.presheaf.stalk x)] → [IsIntegrallyClosed (X.presheaf.stalk x)] →
        ∀ κ : Spec X.functionField ⟶ M,
        κ ≫ p = Spec.map (CommRingCat.ofHom
          (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ X.fromSpecStalk x →
        closure ({κ (IsLocalRing.closedPoint X.functionField)} : Set M) = univ →
          _root_.IsPreconnected (p ⁻¹' {x})) : ZariskiFiberPreconnected := by
  intro M X hM hX s r p _ _ hr proj bir normal x _
  obtain ⟨n, j, hj, e⟩ := proj
  obtain ⟨b, hb⟩ := bir
  have := embedding_finite_type r hr
  have := LocallyOfFiniteType.isLocallyNoetherian r
  have := (normal x).1
  have := (normal x).2
  obtain ⟨κ, hk, hc⟩ := generic_birational_lift p b hb x
  exact transfer r n j p e x κ hk hc

end MMPCheck
