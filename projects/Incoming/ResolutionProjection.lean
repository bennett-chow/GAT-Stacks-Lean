/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the two projections on the resolution open.
-/
import ResolutionLabels

/-! # The projection of the lifted terminal labels

On either side of the transition, project the resolution directly to
the model or lift the terminal labels there. Both points have the same
image in the isomorphism open, so they agree as complex points.
-/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- Only the point identities of the biholomorphism and section are
needed. The morphism R can be the common composite of both models. -/
theorem resolution_projection {M X Y : Scheme.{0}} (p : M ⟶ X) (r : X ⟶ Y)
    (R : M ⟶ Y) (hR : p ≫ r = R) (s : Y ⟶ Sℂ) (sX : X ⟶ Sℂ) (sM : M ⟶ Sℂ)
    (hr : r ≫ s = sX) (hp : p ≫ sX = sM) (U : Y.Opens) [IsIso (r ∣_ U)] :
    letI := ordinaryTopology sM
    let pC := complexPointMap sM sX p hp
    let rC := complexPointMap sX s r hr
    let RC := complexPointMap sM s R (by rw [← hR, Category.assoc, hr, hp])
    let S := {y : OverPoint s | y.val (IsLocalRing.closedPoint ℂ) ∈ U}
    ∀ (Ω : TopologicalSpace.Opens (OverPoint sM)) (c : Ω → S),
      (∀ x, (c x).val = RC x.val) →
    ∀ {V : Type*} (q : V → OverPoint sX) (k : S → V),
      (∀ y, rC (q (k y)) = y.val) →
    ∀ x, q (k (c x)) = pC x.val := by
  let := ordinaryTopology sM
  intro pC rC RC S Ω c hc V q k hk x
  refine Subtype.ext (open_point_unique r U (q (k (c x))).val (pC x.val).val ?_ ?_)
  · have he : (q (k (c x))).val ≫ r = x.val.val ≫ R :=
      congrArg Subtype.val ((hk (c x)).trans (hc x))
    change (q (k (c x))).val ≫ r = (x.val.val ≫ p) ≫ r
    rw [Category.assoc, hR]
    exact he
  exact show rC (q (k (c x))) ∈ S by rw [hk]; exact (c x).property

end MMPCheck.Projective
