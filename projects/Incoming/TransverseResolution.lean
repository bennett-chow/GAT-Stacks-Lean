/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of two formulations of simple normal crossings.
-/
import CrossingResolution
import ResolutionDimension

/-! # Regularity and transverse equations on the given resolution

At a closed point, extend the classes of the actual equations to
a basis of the cotangent space, keeping each specified lift. Conversely
the local parameters imply regularity and independent classes.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry IsLocalRing
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} {δ : Type*}

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The full exceptional set, regularity at closed points, and independent
local equations of exactly the components through the point. -/
structure TransverseResolution (p : M ⟶ X) (z : δ → M) : Prop where
  distinct : Function.Injective z
  nonempty : ∃ x : M, ∃ U : X.Opens, p x ∈ U ∧ IsIso (p ∣_ U)
  support : ∀ x : M, (∀ i, ¬ z i ⤳ x) ↔ ∃ U : X.Opens, p x ∈ U ∧ IsIso (p ∣_ U)
  regular : ∀ x : M, IsClosed {x} → IsRegularLocalRing (M.presheaf.stalk x)
  transverse : ∀ x : M, IsClosed {x} →
    let R := M.presheaf.stalk x
    ∃ a : {i // z i ⤳ x} → maximalIdeal R,
      LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent (a i)) ∧
      ∀ i, ∀ hi : z i ⤳ x, Ideal.comap (M.presheaf.stalkSpecializes hi).hom
        (maximalIdeal (M.presheaf.stalk (z i))) = Ideal.span {(a ⟨i, hi⟩ : R)}

/-- Passing to generators of the maximal ideal keeps the original
local equations, including their principal ideals. -/
theorem crossing_of_equations [IsLocallyNoetherian M] (z : δ → M) (n : ℕ)
    (h : crossing_equations z n) : CrossingParameters z n := by
  intro x hx R
  obtain ⟨hn, a, ha, he⟩ := h x hx
  obtain ⟨t, k, ht, hk, heq⟩ := parameters_preserving_equations hn a ha
  have hm (i) : t i ∈ maximalIdeal R := by
    rw [ht]
    exact Ideal.subset_span (Set.mem_range_self _)
  let u : Fin n → maximalIdeal R := fun i => ⟨t i, hm i⟩
  refine ⟨u, k, ?_, hk, ?_⟩
  · apply Submodule.map_injective_of_injective (maximalIdeal R).subtype_injective
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact ht.symm
  intro i hi
  change _ = Ideal.span {t (k ⟨i, hi⟩)}
  rw [heq]
  exact he i hi

/-- The equivalence uses the birational open to recover the dimension
of the local rings upstairs. -/
theorem transverse_iff_coordinates [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (s : M ⟶ Sℂ) (r : X ⟶ Sℂ) [LocallyOfFiniteType s]
    [LocallyOfFiniteType r] (hs : p ≫ r = s) (z : δ → M) (n : ℕ)
    (hd : Order.krullDim X = ↑(n + 2 : ℕ)) :
    TransverseResolution p z ↔ ResolutionCoordinates p z (n + 2) := by
  constructor
  · intro h
    have := LocallyOfFiniteType.isLocallyNoetherian s
    refine ⟨h.distinct, h.nonempty, h.support, crossing_of_equations z _ ?_⟩
    intro x hx
    obtain ⟨a, O, ha, hi⟩ := h.nonempty
    exact ⟨resolution_cotangent_rank p s r hs O ⟨⟨p a, ha⟩⟩ hi _ hd x hx (h.regular x hx),
      h.transverse x hx⟩
  intro h
  obtain ⟨_, _, _, hr, he⟩ := crossing_resolution p s r hs z n hd h
  exact ⟨h.distinct, h.nonempty, h.support, hr, fun x hx => (he x hx).2⟩

end MMPCheck.Projective
end
