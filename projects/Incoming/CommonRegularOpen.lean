/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted choice of common regular labels for the two models.
-/
import RegularTarget
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrincipal
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # A common open for the two markings

Intersect the incoming regular target open with any isomorphism open
of the outgoing map. The original stalk maps transport regularity to
both full inverse images.
-/

open AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates CategoryTheory
open DifferentialGeometry.PDE.RicciFlow
open private disc_shrink_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrincipal
open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X X' Y : Scheme.{0}}

private theorem regular_above_target (p : X ⟶ Y) (s : Y ⟶ Sℂ) (sX : X ⟶ Sℂ)
    (hp : p ≫ s = sX) (G : Y.Opens) [IsIso (p ∣_ G)]
    (hreg : ∀ y : OverPoint s, underlyingPoint s y ∈ G →
      IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s y)))
    (x : OverPoint sX) (hx : p (underlyingPoint sX x) ∈ G) :
    IsRegularLocalRing (X.presheaf.stalk (underlyingPoint sX x)) := by
  let y : OverPoint s := ⟨x.val ≫ p, by rw [Category.assoc, hp]; exact x.property⟩
  let t := underlyingPoint sX x
  have : IsIso (p.stalkMap t) := original_iso p G ⟨t, hx⟩
  have : IsRegularLocalRing (Y.presheaf.stalk (p t)) := hreg y hx
  exact IsRegularLocalRing.of_ringEquiv (asIso (p.stalkMap t)).commRingCatIsoToRingEquiv

/-- The incoming target regularity suffices for both sources. The outgoing
structure map may be written using the identity at its artificial endpoint. -/
theorem common_regular_open [PreirreducibleSpace Y] (π : X ⟶ Y) (r : X' ⟶ Y)
    (s : Y ⟶ Sℂ) (sX : X' ⟶ Sℂ) (hr : r ≫ s = sX)
    (U W : Y.Opens) (hu : Nonempty U) (hw : Nonempty W)
    [IsIso (π ∣_ U)] [IsIso (r ∣_ W)]
    (hreg : ∀ y : OverPoint s, underlyingPoint s y ∈ U →
      IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s y))) :
    ∃ G : Y.Opens, Nonempty G ∧ G ≤ U ∧ G ≤ W ∧ IsIso (π ∣_ G) ∧ IsIso (r ∣_ G) ∧
      (∀ x : OverPoint (π ≫ s), π (underlyingPoint (π ≫ s) x) ∈ G →
        IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s) x))) ∧
      (∀ x : OverPoint sX, r (x.val (IsLocalRing.closedPoint ℂ)) ∈ G →
        IsRegularLocalRing (X'.presheaf.stalk (x.val (IsLocalRing.closedPoint ℂ)))) := by
  let G := U ⊓ W
  obtain ⟨u⟩ := hu
  obtain ⟨w⟩ := hw
  obtain ⟨y, hy⟩ := nonempty_preirreducible_inter U.isOpen W.isOpen
    ⟨u.val, u.property⟩ ⟨w.val, w.property⟩
  have hi : G ≤ U := inf_le_left
  have ho : G ≤ W := inf_le_right
  have hπ := disc_shrink_iso π hi
  have hr' := disc_shrink_iso r ho
  have hg : ∀ z : OverPoint s, underlyingPoint s z ∈ G →
      IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s z)) :=
    fun z hz => hreg z (hi hz)
  exact ⟨G, ⟨⟨y, hy⟩⟩, hi, ho, hπ, hr', regular_above_target π s (π ≫ s) rfl G hg,
    regular_above_target r s sX hr G hg⟩

end MMPCheck.Projective
