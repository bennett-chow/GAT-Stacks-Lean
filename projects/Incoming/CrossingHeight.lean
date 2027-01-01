/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted codimension calculation for the incoming resolution.
-/
import ResolutionDimension
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Codimension from a local equation on the resolution

The points above the prime of a component in the local spectrum are exactly
the generizations of its generic point in the resolution. Thus one stalk
where the prime is principal suffices.
-/

open AlgebraicGeometry CategoryTheory

namespace MMPCheck.Projective

/-- A proper irreducible component with a principal prime at one of its
points has codimension one. No choice of coordinates is needed. -/
theorem crossing_height {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    (z x : M) (hne : z ≠ genericPoint M) (h : z ⤳ x) (f : M.presheaf.stalk x)
    (hf : Ideal.comap (M.presheaf.stalkSpecializes h).hom
      (IsLocalRing.maximalIdeal (M.presheaf.stalk z)) = Ideal.span {f}) :
    Order.coheight z = 1 := by
  let g : Spec (M.presheaf.stalk x) → M := M.fromSpecStalk x
  have hg (a b : Spec (M.presheaf.stalk x)) : g a ≤ g b ↔ a ≤ b := by
    rw [Scheme.le_iff_specializes, Scheme.le_iff_specializes]
    exact (M.fromSpecStalk x).isEmbedding.isInducing.specializes_iff
  have hl (a b : Spec (M.presheaf.stalk x)) : g a < g b ↔ a < b := by
    rw [lt_iff_le_not_ge, hg, hg, ← lt_iff_le_not_ge]
  have hr : Set.range g = {y : M | y ⤳ x} := Scheme.range_fromSpecStalk
  have lift (a : Spec (M.presheaf.stalk x)) (b : M) (hab : g a < b) :
      ∃ c, a < c ∧ g c = b := by
    have ha : g a ⤳ x := by
      have hga : g a ∈ Set.range g := ⟨a, rfl⟩
      rw [hr] at hga
      exact hga
    have hb : b ∈ Set.range g := by
      rw [hr]
      exact (Scheme.le_iff_specializes.mp hab.le).trans ha
    obtain ⟨c, rfl⟩ := hb
    exact ⟨c, (hl a c).mp hab, rfl⟩
  let q : Spec (M.presheaf.stalk x) := Spec.map (M.presheaf.stalkSpecializes h)
    (IsLocalRing.closedPoint (M.presheaf.stalk z))
  have hq : g q = z := by
    have ht := Scheme.fromSpecStalk_closedPoint (x := z)
    rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h] at ht
    exact ht
  have hp : q.asIdeal = Ideal.span {f} := hf
  have hu : ¬ IsUnit f := fun u => q.isPrime.ne_top (hp.trans (Ideal.span_singleton_eq_top.mpr u))
  apply le_antisymm
  · have hm : StrictMono g := by
      intro a b hab
      exact (hl a b).mpr hab
    have he := Order.coheight_eq_of_strictMono g hm lift q
    rw [hq, ← idealHeight_eq_coheight (M.presheaf.stalk x) q, hp] at he
    exact he.symm.trans_le (Ideal.height_span_singleton_le_one hu)
  have hupp (y : M) : y ≤ genericPoint M :=
    Scheme.le_iff_specializes.mpr (genericPoint_specializes y)
  have hz : z < genericPoint M :=
    lt_iff_le_not_ge.mpr ⟨hupp z, fun hle =>
      hne ((Scheme.le_iff_specializes.mp hle).antisymm (genericPoint_specializes z)).eq⟩
  have hb := Order.coheight_add_one_le hz
  rw [Order.coheight_eq_zero.mpr (show IsMax (genericPoint M) from fun _ _ => hupp _),
    zero_add] at hb
  exact hb

end MMPCheck.Projective
