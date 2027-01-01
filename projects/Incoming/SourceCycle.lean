/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted construction of the canonical divisor from the Cartier multiple.
-/
import FrameOrder
import PrimeCycle
import CartierPullback

/-! # Constructing the canonical cycles from prime coefficients

For the source, support is controlled by the Cartier multiple. On either
model, integral closedness at the primes suffices to realize the given
order by a generator of the top differential image.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
  {K : Type*} [Field K] [Algebra ℂ K] {n : ℕ}

/-- Only the prime stalks enter the identification with a canonical divisor. -/
theorem canonical_of_prime_values (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (e : K ≃+* X.functionField)
    (he : ∀ z : ℂ, e (algebraMap ℂ K z) =
      X.presheaf.germ ⊤ (genericPoint X) (by simp) (baseSection s z))
    (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K))
    (hn : ∀ x : X, Order.coheight x = 1 → IsIntegrallyClosed (X.presheaf.stalk x))
    (D₀ : AlgebraicCycle X ℤ) (hw : D₀.IsWeilDivisor)
    (h : ∀ x : X, Order.coheight x = 1 → D₀ x = frameOrder e Q x) :
    IsCanonicalDivisorOf s e he Q D₀ := by
  refine ⟨hw, fun x hx => ?_⟩
  obtain ⟨g, hg, hs, hv⟩ := canonical_order_at_prime s e he Q x hx (hn x hx)
  exact ⟨g, hg, (top_differential_image s e he Q x).trans hs, (h x hx).trans hv.symm⟩

/-- A positive Cartier multiple controls the support. The equality with
the chosen local equations extends by zero off codimension one. -/
theorem source_cycle [CompactSpace X] {κ : Type*} (U : κ → X.Opens)
    (d : κ → X.functionField) (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k → ∃ u : X.presheaf.stalk x, IsUnit u ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (v : X → ℤ)
    (hc : ∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x = (ℓ : ℤ) * v x) :
    ∃! D : AlgebraicCycle X ℤ, (D.IsWeilDivisor ∧
      ∀ x : X, Order.coheight x = 1 → D x = v x) ∧
        ∀ j, ∀ x ∈ U j, Scheme.ord (d j) x = (ℓ : ℤ) * D x := by
  have hi : respects_stalks (𝟙 X) (RingEquiv.refl X.functionField) := by
    intro x a
    rw [Scheme.Hom.stalkMap_id]
    rfl
  obtain ⟨P, _, hP⟩ :=
    (cartier_pullback_cycle _ _ hi U d cover hd ht).exists
  have hs (x : X) (hx : Order.coheight x = 1) (_ : x ∉ Set.range (Empty.elim : Empty → X))
      (hz : P x = 0) : v x = 0 := by
    obtain ⟨j, hj⟩ := cover x
    have h : P x = Scheme.ord (d j) x := hP j x hj
    rw [h, hc j x hj hx] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hℓ.ne')
  obtain ⟨D₀, hD, hu⟩ := prime_cycle v P Empty.elim hs
  refine ⟨D₀, ⟨hD, ?_⟩, fun E hE => hu E hE.1⟩
  intro j x hx
  by_cases h : Order.coheight x = 1
  · rw [hD.2 x h, hc j x hx h]
  rw [Scheme.ord_eq_zero_of_coheight_neq_one h, weil_off_prime hD.1 h, mul_zero]

end MMPCheck.Projective
end
