/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation using Peng Lu's transition and finite-support proofs.
-/
import CanonicalOrders
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointorders

/-! # The Weil divisor of the pullback of the given Cartier multiple

Start with any cover by Cartier charts. The equation at a point in the
application can be selected from any chart containing it. This selection
is made on scheme points, before passing to the ordinary complex space.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory DifferentialGeometry.PDE.RicciFlow
open private transition_order from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdivisor
open private orders_finite from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointorders

namespace MMPCheck.Projective

variable {X M : Scheme.{0}} [IsIntegral X] [IsIntegral M]

/-- Choose the chart indices themselves, so that equations, transition units
and metric weights can all be restricted along the same function. -/
theorem cartier_centers {J : Type*} (U : J → X.Opens) (d : J → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k →
      ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k) :
    ∃ c : X → J, (∀ x : X, x ∈ U (c x) ∧ d (c x) ≠ 0) ∧
      ∀ j, ∀ x ∈ U j, ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField u * d (c x) := by
  choose c hc using cover
  exact ⟨c, fun x => ⟨hc x, hd _⟩, fun j x hx => ht j (c x) x hx (hc x)⟩

/-- The pullback has one well-defined Weil divisor. This applies also to
a divisor on M whose center has higher codimension. Taking p to be the
identity computes the Weil divisor of the Cartier multiple on X. -/
theorem cartier_pullback_cycle [IsLocallyNoetherian M] [CompactSpace M]
    (p : M ⟶ X) (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    {J : Type*} (U : J → X.Opens) (d : J → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k →
      ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k) :
    ∃! D : AlgebraicCycle M ℤ, D.IsWeilDivisor ∧
      ∀ j, ∀ y : M, p y ∈ U j → D y = Scheme.ord (e (d j)) y := by
  obtain ⟨c, hc, hu⟩ := cartier_centers U d cover hd ht
  let f := fun y : M => Scheme.ord (e (d (c (p y)))) y
  have local_eq (j : J) (y : M) (hy : p y ∈ U j) : f y = Scheme.ord (e (d j)) y := by
    by_cases h : Order.coheight y = 1
    · obtain ⟨u, ha, hb⟩ := hu j _ hy
      exact (transition_order p e.toRingHom he y h _ _ (hc _).2 u ha hb).symm
    exact (Scheme.ord_eq_zero_of_coheight_neq_one h _).trans
      (Scheme.ord_eq_zero_of_coheight_neq_one h _).symm
  let D : AlgebraicCycle M ℤ := ⟨f, Set.subset_univ _, fun y _ => by
    let j := c (p y)
    let W := p ⁻¹ᵁ U j
    have hw : y ∈ W := (hc _).1
    refine ⟨W, W.isOpen.mem_nhds hw, ?_⟩
    have hn := (map_ne_zero_iff e e.injective).mpr (hd j)
    apply (orders_finite (e (d j)) hn).subset
    intro z hz
    exact fun h => hz.2 ((local_eq j z hz.1).trans h)⟩
  refine ⟨D, ⟨?_, local_eq⟩, ?_⟩
  · intro y hy
    change Order.coheight y = 1
    by_contra hn
    exact hy (Scheme.ord_eq_zero_of_coheight_neq_one hn _)
  · intro E hE
    ext y
    exact hE.2 (c (p y)) y (hc _).1

end MMPCheck.Projective
end
