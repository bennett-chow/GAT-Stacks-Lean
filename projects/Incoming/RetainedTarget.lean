/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted identification of the retained ordinary target points.
-/
import AffineDomainTransfer
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcomposition
import Mathlib.Topology.LocalAtTarget

/-! # The marking on the chosen ordinary open

Restrict the algebraic map to obtain injectivity. For continuity of
the inverse, restrict the closed map on the whole ordinary point space
to the entire inverse image. The chosen open need not be compact.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates
open AlgebraicGeometry.ProjectiveComplexPoints DifferentialGeometry.PDE.RicciFlow Set

namespace MMPCheck

private theorem retained_point_injective {X Y : Scheme.{0}} (π : X ⟶ Y)
    (G : Y.Opens) [IsIso (π ∣_ G)]
    (a b : Spec (CommRingCat.of ℂ) ⟶ X)
    (ha : π (a (IsLocalRing.closedPoint ℂ)) ∈ G)
    (hb : π (b (IsLocalRing.closedPoint ℂ)) ∈ G)
    (he : a ≫ π = b ≫ π) : a = b := by
  let U := π ⁻¹ᵁ G
  have hr (x : Spec (CommRingCat.of ℂ) ⟶ X)
      (hx : π (x (IsLocalRing.closedPoint ℂ)) ∈ G) : Set.range x ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι U]
    rintro _ ⟨u, rfl⟩
    rw [show u = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
    exact hx
  let a' := IsOpenImmersion.lift U.ι a (hr a ha)
  let b' := IsOpenImmersion.lift U.ι b (hr b hb)
  have hfa : a' ≫ U.ι = a := IsOpenImmersion.lift_fac U.ι a (hr a ha)
  have hfb : b' ≫ U.ι = b := IsOpenImmersion.lift_fac U.ι b (hr b hb)
  have he' : a' = b' := by
    rw [← cancel_mono (π ∣_ G), ← cancel_mono G.ι, Category.assoc, Category.assoc,
      morphismRestrict_ι, ← Category.assoc, ← Category.assoc, hfa, hfb]
    exact he
  rw [← hfa, ← hfb, he']

private theorem retained_preimage {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [T2Space B]
    {p : A → B} (hp : nativeDiscPointConnectedMap p)
    (S : Set B) (hi : Set.InjOn p (p ⁻¹' S)) :
    ∃ e : ↥(p ⁻¹' S) ≃ₜ ↥S, ∀ x, (e x).val = p x.val := by
  have hs : Function.Surjective p := fun y => (hp.2 y).nonempty
  have hb : Function.Bijective (S.restrictPreimage p) :=
    ⟨fun x y h => Subtype.ext (hi x.property y.property (congrArg Subtype.val h)),
      S.restrictPreimage_surjective hs⟩
  exact ⟨(Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed
    hp.1.restrictPreimage (hp.1.isClosedMap.restrictPreimage S), fun _ => rfl⟩

/-- The original algebraic marking identifies the nested open in the
regular locus with the subspace of ordinary target points over G.
Both the point map and the underlying scheme point are specified. -/
theorem retained_target {X Y : Scheme.{0}} (π : X ⟶ Y) (s : Y ⟶ Spec (CommRingCat.of ℂ))
    (G : Y.Opens) [IsIso (π ∣_ G)]
    (hreg : ∀ x : OverPoint (π ≫ s), π (underlyingPoint (π ≫ s) x) ∈ G →
      IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s) x))) :
    letI := ordinaryTopology (π ≫ s)
    letI := ordinaryTopology s
    ∀ [CompactSpace (OverPoint (π ≫ s))] [T2Space (OverPoint s)],
    let πC := complexPointMap (π ≫ s) s π rfl
    nativeDiscPointConnectedMap πC →
    let V := {x : OverPoint (π ≫ s) //
      IsRegularLocalRing (X.presheaf.stalk (underlyingPoint (π ≫ s) x))}
    let z := fun x : V => underlyingPoint (π ≫ s) x.val
    ∀ (O : TopologicalSpace.Opens V),
      (∀ x, x ∈ O ↔ ∃ U : Y.Opens, π (z x) ∈ U ∧ IsIso (π ∣_ U)) →
    ∀ (D : TopologicalSpace.Opens O),
      (∀ x : O, x ∈ D ↔ π (z x.val) ∈ G) →
      ∃ e : D ≃ₜ ↥(underlyingPoint s ⁻¹' (G : Set Y)),
        (∀ x : D, (e x).val = πC x.val.val.val) ∧
        (∀ x : D, underlyingPoint s (e x).val = π (z x.val.val)) ∧
        ∀ y, πC (e.symm y).val.val.val = y.val := by
  let := ordinaryTopology (π ≫ s)
  let := ordinaryTopology s
  intro _ _ πC hp V z O ho D hd
  let S := underlyingPoint s ⁻¹' (G : Set Y)
  have hi : Set.InjOn πC (πC ⁻¹' S) := by
    intro x hx y hy hxy
    exact Subtype.ext (retained_point_injective π G x.val y.val hx hy (congrArg Subtype.val hxy))
  obtain ⟨e, he⟩ := retained_preimage hp S hi
  let W := ↥(πC ⁻¹' S)
  let a : W → V := fun x => ⟨x.val, hreg x.val x.property⟩
  let b : W → O := fun x => ⟨a x, (ho (a x)).2 ⟨G, x.property, inferInstance⟩⟩
  let c : W → D := fun x => ⟨b x, (hd (b x)).2 x.property⟩
  let d : D → W := fun x => ⟨x.val.val.val, (hd x.val).1 x.property⟩
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have hb : Continuous b := ha.subtype_mk _
  let j : D ≃ₜ W :=
    { toFun := d
      invFun := c
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := hb.subtype_mk _ }
  let u := j.trans e
  have hu (x : D) : (u x).val = πC x.val.val.val := he (j x)
  refine ⟨u, hu, fun x => congrArg (underlyingPoint s) (hu x), ?_⟩
  intro y
  exact (hu (u.symm y)).symm.trans (congrArg Subtype.val (u.apply_symm_apply y))

end MMPCheck
