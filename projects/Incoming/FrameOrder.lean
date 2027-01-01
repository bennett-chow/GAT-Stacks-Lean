/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the canonical orders under a stalk isomorphism.
-/
import CanonicalLine

/-! # Comparing the orders of one rational top form

The frame lives on the source field. On a birational model it is read
through the pullback on function fields. It suffices to compare the
sets of orders of the nonzero minors before taking the minimum.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory KaehlerDifferential
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X]
  {K : Type*} [Field K] [Algebra ℂ K] {n : ℕ}

/-- The order of the rational wedge of the basis on the indicated model.
Only values at codimension one are used. -/
def frameOrder (e : K ≃+* M.functionField)
    (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K)) (y : M) : ℤ :=
  canonicalOrderAt y (fun u : Fin n → M.presheaf.stalk y => e (Q.det fun i =>
    D ℂ K (e.symm (algebraMap (M.presheaf.stalk y) M.functionField (u i)))))

/-- The order is characterized by the actual image of the top exterior
power in the rational line. -/
theorem frame_order_iff (s : M ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (e : K ≃+* M.functionField)
    (he : ∀ z : ℂ, e (algebraMap ℂ K z) =
      M.presheaf.germ ⊤ (genericPoint M) (by simp) (baseSection s z))
    (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K))
    (hn : ∀ x : M, IsIntegrallyClosed (M.presheaf.stalk x))
    (D₀ : AlgebraicCycle M ℤ) :
    IsCanonicalDivisorOf s e he Q D₀ ↔ D₀.IsWeilDivisor ∧
      ∀ x : M, Order.coheight x = 1 → D₀ x = frameOrder e Q x :=
  canonical_divisor_iff s e he Q hn D₀

/-- If the pullback on the stalk is onto and it preserves orders, it
also preserves the order of the rational form. -/
theorem frame_order_transport [Algebra ℂ X.functionField]
    (p : M ⟶ X) (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    (Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField))
    (y : M) (hs : Function.Surjective (p.stalkMap y))
    (ho : ∀ a : X.functionField, a ≠ 0 → Scheme.ord (e a) y = Scheme.ord a (p y)) :
    frameOrder e Q y = frameOrder (RingEquiv.refl X.functionField) Q (p y) := by
  let a := fun u : Fin n → X.presheaf.stalk (p y) =>
    Q.det fun i => D ℂ X.functionField
      (algebraMap (X.presheaf.stalk (p y)) X.functionField (u i))
  let b := fun u : Fin n → M.presheaf.stalk y =>
    e (Q.det fun i => D ℂ X.functionField
      (e.symm (algebraMap (M.presheaf.stalk y) M.functionField (u i))))
  have eq (u : Fin n → X.presheaf.stalk (p y)) : b (p.stalkMap y ∘ u) = e (a u) := by
    simp only [a, b, Function.comp_apply, ← he y, RingEquiv.symm_apply_apply]
  have same : {m : ℤ | ∃ v, b v ≠ 0 ∧ Scheme.ord (b v) y = m} =
      {m : ℤ | ∃ u, a u ≠ 0 ∧ Scheme.ord (a u) (p y) = m} := by
    ext m
    constructor
    · rintro ⟨v, hv, rfl⟩
      choose u hu using fun i => hs (v i)
      have hb : b v = e (a u) := (congrArg b (funext hu).symm).trans (eq u)
      rw [hb, map_ne_zero_iff e e.injective] at hv
      exact ⟨u, hv, by rw [hb, ho _ hv]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨p.stalkMap y ∘ u, by rw [eq, map_ne_zero_iff e e.injective]; exact hu,
        by rw [eq, ho _ hu]⟩
  exact congrArg (fun S : Set ℤ => -sInf S) same

end MMPCheck.Projective
end
