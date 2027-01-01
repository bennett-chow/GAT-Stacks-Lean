/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted use of the retained target on the common open.
-/
import RetainedTarget

/-! # Uniqueness of a complex point above an isomorphism open -/

open AlgebraicGeometry CategoryTheory

namespace MMPCheck

open private retained_point_injective from RetainedTarget

/-- Equality of the image arrows puts both points over the same open.
The isomorphism on the inverse image then identifies the arrows themselves. -/
theorem Projective.open_point_unique {X N : Scheme.{0}} (r : X ⟶ N) (U : N.Opens)
    [IsIso (r ∣_ U)] (x y : Spec (CommRingCat.of ℂ) ⟶ X) (he : x ≫ r = y ≫ r)
    (hu : r (x (IsLocalRing.closedPoint ℂ)) ∈ U) : x = y := by
  refine retained_point_injective r U x y hu ?_ he
  change (x ≫ r) (IsLocalRing.closedPoint ℂ) ∈ U at hu
  rw [he] at hu
  exact hu

end MMPCheck
