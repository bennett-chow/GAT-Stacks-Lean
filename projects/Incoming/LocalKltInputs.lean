/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu local resolution criteria.
-/
import TransverseExceptionalSet
import ResolutionDiscrepancies
import LocalOrderTest

/-! # Local inputs on a prescribed log resolution

The product describes the whole exceptional set on the stalk spectrum.
The order equation uses the specified discrepancy of each component.
The Cartier multiple for this test can differ from the metric index.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing
namespace MMPCheck.Projective

variable {M X : Scheme.{0}}

/-- A local product of transverse reduced integral component equations.
No indexing of its factors by the global components is required. -/
def PrimeCrossingProducts (p : M ⟶ X) : Prop :=
  ∀ x : M, IsClosed {x} →
    let R := M.presheaf.stalk x
    ∃ (r : ℕ) (t : Fin r → maximalIdeal R),
      LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent (t i)) ∧
      (∀ i, (Ideal.span {(t i : R)}).IsPrime) ∧
      ∀ q : Spec R, M.fromSpecStalk x q ∈ exceptionalSet p ↔ ∏ i, (t i : R) ∈ q.asIdeal

/-- Index the equations by the actual exceptional components. -/
def IncidentEquations : Prop :=
  ∀ {M X : Scheme.{0}} (p : M ⟶ X), PrimeCrossingProducts p → ExceptionalCrossings p

variable [IsIntegral M] [IsIntegral X] [IsLocallyNoetherian M] [IsLocallyNoetherian X]
    {δ : Type*} [Fintype δ] {n : ℕ}

/-- Closed-center Cartier tests and a signed integer order on each
exceptional prime. This includes every prime of discrepancy zero. -/
def IntegerOrders (p : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ))
    (z : δ → M) (α : δ → ℝ) (e : X.functionField ≃+* M.functionField) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField) → ℕ → Prop := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  exact fun Q m => 0 < m ∧
    (∀ x : X, IsClosed {x} → ∃ d, LocalEquation (multipleOrders m Q) x d) ∧
    ∀ i, ∃ d, LocalEquation (multipleOrders m Q) (p (z i)) d ∧
      let b : ℤ := (m : ℤ) * frameOrder e Q (z i) - Scheme.ord (e d) (z i)
      1 - (m : ℤ) ≤ b ∧ α i = (b : ℝ) / m

variable [CompactSpace M] [CompactSpace X]

/-- The order tests characterize the original cycle statement with the
same coefficients, rational basis, field map and Cartier index. -/
def LocalKlt (p : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType s] [LocallyOfFiniteType (p ≫ s)] (z : δ → M) (m n : ℕ) : Prop :=
  ResolutionCoordinates p z m → (∀ i, Order.coheight (z i) = 1) →
  (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
  ∀ (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e),
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ (Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField))
      (ℓ : ℕ) (α : δ → ℝ),
      IntegerOrders p s z α e Q ℓ ↔ ResolutionDiscrepancies p s z α e he Q ℓ

end MMPCheck.Projective
end
