/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the regular labels on a common algebraic open.
-/
import AffineDomainTransfer
import ResolutionDimension
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCommonIso
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks

/-! # A nonempty target open covered by the incoming labels

Shrink an isomorphism open of the contraction so that its entire inverse
image lies in an isomorphism open of the resolution. The two maps then
give labels in the original comparison domain over every point of this open.
-/

open AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates CategoryTheory
open DifferentialGeometry.PDE.RicciFlow
open private height_dimension from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
open private canonical_pullback from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield

namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {M X X' : Scheme.{0}} [IsIntegral X]

/-- A single label in W supplies the initial pair of isomorphism opens.
Surjectivity then covers the complex points of the smaller target open. -/
theorem target_cover (p₀ : M ⟶ X) (π : X ⟶ X') (s' : X' ⟶ Sℂ)
    [TopologicalSpace (OverPoint ((p₀ ≫ π) ≫ s'))]
    (Ω : TopologicalSpace.Opens (OverPoint ((p₀ ≫ π) ≫ s'))) (W : TopologicalSpace.Opens Ω)
    (hΩ : ∀ y, y ∈ Ω ↔ ∃ O : X.Opens,
      p₀ (underlyingPoint ((p₀ ≫ π) ≫ s') y) ∈ O ∧ IsIso (p₀ ∣_ O))
    (hW : Nonempty W)
    (mem : ∀ x : Ω, x ∈ W ↔ ∃ U : X'.Opens,
      π (p₀ (underlyingPoint ((p₀ ≫ π) ≫ s') x.val)) ∈ U ∧ IsIso (π ∣_ U))
    (q : OverPoint ((p₀ ≫ π) ≫ s') → OverPoint s') (hsurj : Function.Surjective q)
    (hq : ∀ y, (q y).val = y.val ≫ p₀ ≫ π) :
    ∃ G : X'.Opens, Nonempty G ∧
      ∀ y : OverPoint s', underlyingPoint s' y ∈ G → ∃ x : W, q x.val.val = y := by
  obtain ⟨w⟩ := hW
  obtain ⟨O, ho, hi⟩ := (hΩ w.val.val).mp w.val.property
  obtain ⟨U, hu, hj⟩ := (mem w.val).mp w.property
  obtain ⟨G, _, ⟨a⟩, _, hp, hπ, _⟩ :=
    native_disc_common_iso p₀ π O U ⟨⟨_, ho⟩⟩ ⟨⟨_, hu⟩⟩ hi hj
  refine ⟨G, ⟨⟨π a.val, a.property⟩⟩, ?_⟩
  intro y hy
  obtain ⟨z, rfl⟩ := hsurj y
  have hg : π (p₀ (underlyingPoint ((p₀ ≫ π) ≫ s') z)) ∈ G := by
    change (q z).val (IsLocalRing.closedPoint ℂ) ∈ G at hy
    rw [hq z] at hy
    exact hy
  let x : Ω := ⟨z, (hΩ z).mpr ⟨π ⁻¹ᵁ G, hg, hp⟩⟩
  exact ⟨⟨x, (mem x).mpr ⟨G, hg, hπ⟩⟩, rfl⟩

/-- The same function field over the given complex base computes the
Krull dimensions on both sides of the isomorphism open. -/
theorem target_dimension [IsIntegral X'] (π : X ⟶ X') (s' : X' ⟶ Sℂ)
    [LocallyOfFiniteType (π ≫ s')] [LocallyOfFiniteType s']
    (hπ : ∃ U : X'.Opens, Nonempty U ∧ IsIso (π ∣_ U)) :
    Order.krullDim X' = Order.krullDim X := by
  obtain ⟨U, hU, hi⟩ := hπ
  obtain ⟨e, he⟩ := canonical_pullback π U hU hi
  obtain ⟨k, hk⟩ := finite_height_of_finite_type (π ≫ s')
  have hk' := (native_disc_marking_pointheight (π ≫ s') k hk).2 π s' rfl e he
  exact (height_dimension s' k hk').trans (height_dimension (π ≫ s') k hk).symm

end MMPCheck.Projective
