/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted choice of the common regular target open.
-/
import ResolutionLift
import CrossingResolution
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCommonIso
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # A nonempty target open with regular full inverse image -/

noncomputable section
open AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates CategoryTheory
open DifferentialGeometry.PDE.RicciFlow
open private original_iso from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {M X Y : Scheme.{0}}

/-- Every complex point under the isomorphism open of the resolution
has a regular stalk. Use the actual point and the original stalk map. -/
theorem regular_over_resolution (p : M ⟶ X) (s : X ⟶ Sℂ) [LocallyOfFiniteType (p ≫ s)]
    (hr : ∀ t : M, IsClosed {t} → IsRegularLocalRing (M.presheaf.stalk t))
    (V : X.Opens) [IsIso (p ∣_ V)] (x : OverPoint s) (hx : underlyingPoint s x ∈ V) :
    IsRegularLocalRing (X.presheaf.stalk (underlyingPoint s x)) := by
  obtain ⟨y, hy⟩ := resolution_lift p s V x hx
  let t := underlyingPoint (p ≫ s) y
  have hc : IsClosed {t} := ((pointEquivClosedPoint (p ≫ s)) y).property
  have he : p t = underlyingPoint s x :=
    congrArg (fun q : Sℂ ⟶ X => q (IsLocalRing.closedPoint ℂ)) hy
  have : IsIso (p.stalkMap t) := original_iso p V ⟨t, show p t ∈ V by rw [he]; exact hx⟩
  have := hr t hc
  rw [← he]
  exact IsRegularLocalRing.of_ringEquiv (asIso (p.stalkMap t)).commRingCatIsoToRingEquiv.symm

/-- Regularity on the full inverse image of G implies regularity at
each complex point of G by the same stalk isomorphism. -/
theorem regular_on_target (π : X ⟶ Y) (s : Y ⟶ Sℂ) (G : Y.Opens) [IsIso (π ∣_ G)]
    (hr : ∀ x : OverPoint (π ≫ s), π (underlyingPoint (π ≫ s) x) ∈ G →
      IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s) x)))
    (y : OverPoint s) (hy : underlyingPoint s y ∈ G) :
    IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s y)) := by
  obtain ⟨x, hx⟩ := resolution_lift π s G y hy
  let t := underlyingPoint (π ≫ s) x
  have he : π t = underlyingPoint s y :=
    congrArg (fun q : Sℂ ⟶ Y => q (IsLocalRing.closedPoint ℂ)) hx
  have ht : π t ∈ G := by rw [he]; exact hy
  have : IsIso (π.stalkMap t) := original_iso π G ⟨t, ht⟩
  have := hr x ht
  rw [← he]
  exact IsRegularLocalRing.of_ringEquiv (asIso (π.stalkMap t)).commRingCatIsoToRingEquiv.symm

/-- Start inside any supplied isomorphism open U. Retain all three
isomorphisms on the smaller open and regularity at each source label. -/
theorem regular_target [IsIntegral X] (p : M ⟶ X) (π : X ⟶ Y) (s : X ⟶ Sℂ)
    [LocallyOfFiniteType (p ≫ s)]
    (hr : ∀ t : M, IsClosed {t} → IsRegularLocalRing (M.presheaf.stalk t))
    (hp : ∃ t : M, ∃ V : X.Opens, p t ∈ V ∧ IsIso (p ∣_ V))
    (U : Y.Opens) (hu : Nonempty U) (hi : IsIso (π ∣_ U)) :
    ∃ G : Y.Opens, Nonempty G ∧ G ≤ U ∧ IsIso (π ∣_ G) ∧ IsIso (p ∣_ π ⁻¹ᵁ G) ∧
      IsIso ((p ≫ π) ∣_ G) ∧
      ∀ x : OverPoint s, π (underlyingPoint s x) ∈ G →
        IsRegularLocalRing (X.presheaf.stalk (underlyingPoint s x)) := by
  obtain ⟨t, V, ht, hv⟩ := hp
  obtain ⟨G, hg, ⟨a⟩, _, h₁, h₂, h₃⟩ :=
    native_disc_common_iso p π V U ⟨⟨p t, ht⟩⟩ hu hv hi
  exact ⟨G, ⟨⟨π a.val, a.property⟩⟩, hg, h₂, h₁, h₃,
    fun x hx => regular_over_resolution p s hr (π ⁻¹ᵁ G) x hx⟩

end MMPCheck.Projective
end
