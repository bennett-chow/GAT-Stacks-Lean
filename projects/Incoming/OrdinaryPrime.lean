/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the canonical and Cartier orders.
-/
import FrameOrder
import IsoPrimeOrder
import ResolutionPrimes

/-! # The canonical multiple over the isomorphism locus

At a nonexceptional prime the stalk and the rational order tests agree
with those downstairs. Hence the discrepancy there vanishes.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X]
  {δ : Type*} {z : δ → M} {m n : ℕ} {p : M ⟶ X}

/-- Transfer the normality of the source and the Cartier equation to
each prime not on the exceptional list. -/
theorem ordinary_prime [Algebra ℂ X.functionField] (res : ResolutionCoordinates p z m)
    (hz : ∀ i, Order.coheight (z i) = 1) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    (Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField))
    (ℓ : ℕ) (y : M) (hy : Order.coheight y = 1) (ho : y ∉ Set.range z)
    (a : X.functionField) (ha : a ≠ 0)
    (hc : Order.coheight (p y) = 1 → Scheme.ord a (p y) =
      (ℓ : ℤ) * frameOrder (RingEquiv.refl X.functionField) Q (p y)) :
    IsIntegrallyClosed (M.presheaf.stalk y) ∧
      Scheme.ord (e a) y = (ℓ : ℤ) * frameOrder e Q y := by
  obtain ⟨hx, hs, hr⟩ := iso_prime_order p e he y hy (off_exceptional_prime res hz y hy ho)
  have hi : Function.Injective (p.stalkMap y) := by
    intro u v hu
    apply IsFractionRing.injective (X.presheaf.stalk (p y)) X.functionField
    apply e.injective
    rw [he y, he y, hu]
  let f := RingEquiv.ofBijective (p.stalkMap y).hom ⟨hi, hs⟩
  have := hn (p y)
  exact ⟨IsIntegrallyClosed.of_equiv f, by
    rw [hr a ha, hc hx, frame_order_transport p e he Q y hs hr]⟩

end MMPCheck.Projective
end
