/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison with the specified Cartier line.
-/
import ResolutionDiscrepancies
import PullbackIndex

/-! # Reconstruct the discrepancy formula in any metric presentation

Start with one presentation of the klt equation. Construct both cycles
for the chosen form before the metric cover is given. The order at each
point upstairs is then read from any local equation downstairs.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X]
  [CompactSpace M] [CompactSpace X]
  {δ : Type*} [Fintype δ] {z : δ → M} {m n : ℕ} {p : M ⟶ X}

/-- The klt presentation and the Hermitian metric need agree on neither
the chosen differential basis nor the Cartier index. The same coefficients
are used at every exceptional prime. -/
theorem metric_cycles (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    [LocallyOfFiniteType (p ≫ s)] (res : ResolutionCoordinates p z m)
    (hz : ∀ i, Order.coheight (z i) = 1) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e) (α : δ → ℝ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    (∃ (Q₀ : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField))
      (a : ℕ), ResolutionDiscrepancies p s z α e he Q₀ a) →
    ∀ Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField),
    ∃ (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ),
      IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX ∧
      IsCanonicalDivisorOf (p ≫ s) e (field_pullback_constants p s e he) Q KM ∧
      (∀ i, -1 < α i) ∧
      (∃ b : ℕ, 0 < b ∧ ∀ x : X, ∃ d, LocalEquation (fun y => (b : ℤ) * KX y) x d) ∧
      ∀ (ℓ : ℕ), 0 < ℓ →
      let v := fun x => (ℓ : ℤ) * KX x
      (∀ x : X, ∃ d, LocalEquation v x d) →
      ∃ P : AlgebraicCycle M ℤ, PullbackOrders p e v P ∧
        (∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ i, Set.indicator {z i} (fun _ => α i) y) ∧
        (∀ i, ∀ d, LocalEquation v (p (z i)) d →
          α i = (KM (z i) : ℝ) - (Scheme.ord (e d) (z i) : ℝ) / ℓ) ∧
        ∀ {κ : Type*} (U : κ → X.Opens) (d : κ → X.functionField)
          (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0),
        (∀ j, ∀ x ∈ U j, Order.coheight x = 1 → Scheme.ord (d j) x = v x) →
        ∃ ht : ∀ j k, ∀ x ∈ U j, x ∈ U k → ∃ u : X.presheaf.stalk x, IsUnit u ∧
            d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k,
          (cartier_pullback_cycle p e he U d cover hd ht).exists.choose = P ∧
          (∀ j, ∀ x ∈ U j, Scheme.ord (d j) x = v x) := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  rintro ⟨Q₀, a, h⟩ Q
  obtain ⟨ha, KX, KM, Pa, hX, hM, hl, hPa, hα, hdsc⟩ :=
    resolution_form s res hz hn e he α a Q₀ Q h
  refine ⟨KX, KM, hX, hM, hα, ⟨a, ha, hl⟩, ?_⟩
  intro ℓ hℓ v hv
  obtain ⟨P, hP, _⟩ := local_pullback p e he hn v hv
  have eq (y : M) : (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ i, Set.indicator {z i} (fun _ => α i) y := by
    rw [hdsc, pullback_index he hn KX ha hℓ hl hv hPa hP y]
  refine ⟨P, hP, eq, ?_, ?_⟩
  · intro i d hd
    rw [exceptional_coefficient res.distinct eq i, hP.2 _ _ hd]
  intro κ U d cover hd ho
  have ht := principal_units hn U d hd v ho
  have hj (j) (y : M) (hy : p y ∈ U j) : P y = Scheme.ord (e (d j)) y :=
    hP.2 y _ ⟨hd j, U j, hy, ho j⟩
  have hpb := cartier_pullback_cycle p e he U d cover hd ht
  refine ⟨ht, hpb.unique hpb.exists.choose_spec ⟨hP.1, hj⟩, ?_⟩
  intro j x hx
  by_cases hc : Order.coheight x = 1
  · exact ho j x hx hc
  simp only [v, Scheme.ord_eq_zero_of_coheight_neq_one hc, weil_off_prime hX.1 hc, mul_zero]

end MMPCheck.Projective
end
