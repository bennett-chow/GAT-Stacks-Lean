/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import CartierStalk
import FrameOrder
import IsoPrimeOrder
import Mathlib.RingTheory.Valuation.ValuationRing

/-! # Transfer of anticanonical sections before choosing the smooth open

Trivialize any base twist on U. Both models use the same rational top form
and the same rational section coefficient. Smallness is used only through
the image of prime divisors on the outgoing side. No canonical class on
the base is required. The Cartier equations on both models are explicit.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

/-- Transfer each section over any base open. Include every prime in the
inverse image before passing to a possibly smaller analytic comparison set. -/
def AnticanonicalTransfer : Prop :=
  ∀ {X Z Y : Scheme.{0}} [IsIntegral X] [IsIntegral Z] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Z] [IsLocallyNoetherian Y]
    [Algebra ℂ Y.functionField]
    (p : X ⟶ Y) (r : Z ⟶ Y)
    (e : Y.functionField ≃+* X.functionField) (f : Y.functionField ≃+* Z.functionField),
    respects_stalks p e → respects_stalks r f →
    Function.Surjective p →
    (∀ z : Z, Order.coheight z = 1 → Order.coheight (r z) = 1) →
    (∀ y : Y, Order.coheight y = 1 → IsIntegrallyClosed (Y.presheaf.stalk y)) →
    (∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) →
    ∀ {n : ℕ} (Q : Module.Basis (Fin n) Y.functionField
      (KaehlerDifferential ℂ Y.functionField)) (m : ℕ) (U : Y.Opens),
    let A := fun x : X => -(m : ℤ) * frameOrder e Q x
    let B := fun z : Z => -(m : ℤ) * frameOrder f Q z
    (∀ x : X, p x ∈ U → ∃ d, LocalEquation A x d) →
    (∀ z : Z, r z ∈ U → ∃ d, LocalEquation B z d) →
    ∀ s : Y.functionField, (∀ x : X, p x ∈ U → e s ∈ cartierStalk A x) →
    ∀ z : Z, r z ∈ U → f s ∈ cartierStalk B z ∧
      ∃ (d : Z.functionField) (a : Z.presheaf.stalk z), LocalEquation B z d ∧
        algebraMap _ Z.functionField a = f s * d

end MMPCheck.Projective
end
