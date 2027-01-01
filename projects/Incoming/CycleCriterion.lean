/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with the stated klt discrepancy equation.
-/
import PrimeCanonicalCycles
import PrimeOrderReverse
import ExceptionalCoefficient
import PrincipalUnits

/-! # The discrepancy equation and the prime tests

Use the same top form on the two varieties. The cycle P is given
locally by pullback of the equations of the specified Cartier multiple.
There is no assumption that the chosen resolution is an isomorphism
over the entire regular locus.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X]
  {δ : Type*} [Fintype δ] {m n : ℕ}

/-- On a fixed resolution, the canonical cycles of a common rational top
form, a Cartier multiple, its pullback, and the strict klt inequalities.
The cover, nonzero local equations and positive index are supplied separately. -/
def CanonicalDiscrepancies (p : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ)) (z : δ → M)
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    {κ : Type*} (U : κ → X.Opens) (d : κ → X.functionField) (ℓ : ℕ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField) → Prop := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  exact fun Q =>
    ∃ (KX : AlgebraicCycle X ℤ) (KM P : AlgebraicCycle M ℤ) (α : δ → ℝ),
      IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX ∧
      IsCanonicalDivisorOf (p ≫ s) e (field_pullback_constants p s e he) Q KM ∧
      (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x = (ℓ : ℤ) * KX x) ∧
      P.IsWeilDivisor ∧ (∀ j, ∀ y : M, p y ∈ U j → P y = Scheme.ord (e (d j)) y) ∧
      (∀ i, -1 < α i) ∧
      ∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ i, Set.indicator {z i} (fun _ => α i) y

variable [CompactSpace M] [CompactSpace X] {z : δ → M} {p : M ⟶ X}

/-- Equivalence on the given cover. The unit transition law follows from
the first prime test by normality. -/
theorem canonical_discrepancies_iff (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    [LocallyOfFiniteType (p ≫ s)] (res : ResolutionCoordinates p z m)
    (hz : ∀ i, Order.coheight (z i) = 1) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    {κ : Type*} (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField),
    CanonicalDiscrepancies p s z e he U d ℓ Q ↔
    (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x =
      (ℓ : ℤ) * frameOrder (RingEquiv.refl X.functionField) Q x) ∧
    (∀ i, ∃ j, p (z i) ∈ U j ∧
      -1 < (frameOrder e Q (z i) : ℝ) - (Scheme.ord (e (d j)) (z i) : ℝ) / ℓ) := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q
  constructor
  · rintro ⟨KX, KM, P, α, hX, hM, hc, _, ho, ha, heq⟩
    constructor
    · intro j x hj hx
      exact (hc j x hj hx).trans (congrArg ((ℓ : ℤ) * ·) (frame_at_prime hX x hx (hn x)))
    intro i
    obtain ⟨j, hj⟩ := cover (p (z i))
    refine ⟨j, hj, ?_⟩
    have hf := frame_at_exceptional hM res.parameters i (hz i)
    have hα := ha i
    rw [exceptional_coefficient res.distinct heq i, hf, ho j _ hj] at hα
    exact hα
  rintro ⟨hc, hk⟩
  have ht := principal_units hn U d hd
    (fun x => (ℓ : ℤ) * frameOrder (RingEquiv.refl X.functionField) Q x) hc
  obtain ⟨KX, KM, α, hX, hM, ho, ha, _, heq⟩ :=
    prime_canonical_cycles s res hz hn e he U d cover hd ht ℓ hℓ Q hc hk
  let hP := (cartier_pullback_cycle p e he U d cover hd ht).exists
  exact ⟨KX, KM, hP.choose, α, hX, hM, fun j x hj _ => ho j x hj,
    hP.choose_spec.1, hP.choose_spec.2, ha, heq⟩

end MMPCheck.Projective
end
