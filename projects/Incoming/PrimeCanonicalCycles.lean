/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted construction of both canonical cycles for the incoming theorem.
-/
import OrdinaryPrime
import ExceptionalNormal
import SourceCycle
import DiscrepancyExtension

/-! # Canonical divisors from the prime tests on the given resolution

For each exceptional prime, check the strict inequality in just one
Cartier chart containing its center. The result gives all coefficients,
including those above centers of codimension greater than one.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X] [CompactSpace M] [CompactSpace X]
  {δ : Type*} [Fintype δ] {z : δ → M} {m n : ℕ} {p : M ⟶ X}

/-- There is no input divisor on either model. The strict inequality is
needed only at the listed exceptional primes. The pullback order can be
computed in any of the charts containing the center. -/
theorem prime_canonical_cycles (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    [LocallyOfFiniteType (p ≫ s)] (res : ResolutionCoordinates p z m)
    (hz : ∀ i, Order.coheight (z i) = 1) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    {κ : Type*} (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k → ∃ u : X.presheaf.stalk x, IsUnit u ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField),
    (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x =
      (ℓ : ℤ) * frameOrder (RingEquiv.refl X.functionField) Q x) →
    (∀ i, ∃ j, p (z i) ∈ U j ∧
      -1 < (frameOrder e Q (z i) : ℝ) - (Scheme.ord (e (d j)) (z i) : ℝ) / ℓ) →
    let P := (cartier_pullback_cycle p e he U d cover hd ht).exists.choose
    ∃ (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ) (α : δ → ℝ),
      IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX ∧
      IsCanonicalDivisorOf (p ≫ s) e (field_pullback_constants p s e he) Q KM ∧
      (∀ j, ∀ x ∈ U j, Scheme.ord (d j) x = (ℓ : ℤ) * KX x) ∧
      (∀ i, -1 < α i) ∧
      (∀ i j, p (z i) ∈ U j →
        α i = (KM (z i) : ℝ) - (Scheme.ord (e (d j)) (z i) : ℝ) / ℓ) ∧
      ∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ i, Set.indicator {z i} (fun _ => α i) y := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q hc hk P
  have := LocallyOfFiniteType.jacobsonSpace (p ≫ s)
  have hP : P.IsWeilDivisor ∧ ∀ j, ∀ y : M, p y ∈ U j → P y = Scheme.ord (e (d j)) y :=
    (cartier_pullback_cycle p e he U d cover hd ht).exists.choose_spec
  obtain ⟨KX, ⟨hw, hv⟩, ho⟩ := (source_cycle U d cover hd ht ℓ hℓ _ hc).exists
  have away (y : M) (hy : Order.coheight y = 1) (h : y ∉ Set.range z) :
      IsIntegrallyClosed (M.presheaf.stalk y) ∧ P y = (ℓ : ℤ) * frameOrder e Q y := by
    obtain ⟨j, hj⟩ := cover (p y)
    rw [hP.2 j y hj]
    exact ordinary_prime res hz hn e he Q ℓ y hy h _ (hd j) (hc j _ hj)
  have hm (y : M) (hy : Order.coheight y = 1) : IsIntegrallyClosed (M.presheaf.stalk y) := by
    by_cases h : y ∈ Set.range z
    · obtain ⟨i, rfl⟩ := h
      exact exceptional_normal res.parameters i
    exact (away y hy h).1
  obtain ⟨KM, ⟨hw', hv'⟩, hdisc⟩ :=
    (discrepancy_extension z res.distinct hz P hP.1 ℓ hℓ (frameOrder e Q)
      (fun y hy h => (away y hy h).2)).exists
  let α := fun i => (frameOrder e Q (z i) : ℝ) - (P (z i) : ℝ) / ℓ
  refine ⟨KX, KM, α, canonical_of_prime_values s _ _ Q (fun x _ => hn x) KX hw hv,
    canonical_of_prime_values (p ≫ s) e _ Q hm KM hw' hv', ho, ?_, ?_, hdisc⟩
  · intro i
    obtain ⟨j, hj, hj'⟩ := hk i
    dsimp only [α]
    rw [hP.2 j _ hj]
    exact hj'
  intro i j hj
  dsimp only [α]
  rw [hP.2 j _ hj, hv' _ (hz i)]

end MMPCheck.Projective
end
