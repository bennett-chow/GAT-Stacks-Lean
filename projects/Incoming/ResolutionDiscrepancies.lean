/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted recovery of the fixed discrepancy coefficients.
-/
import ChangeLocalForm

/-! # The discrepancy equation in the form used for the metric

The presentation of the equation may use its own rational top form and
Cartier index. Keep the actual exceptional coefficients in passing to
the presentation of the adapted measure.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X]
  {δ : Type*} [Fintype δ] {z : δ → M} {m n : ℕ} {p : M ⟶ X}

/-- The discrepancy equation for a single common rational form given
by a basis of differentials. The index is part of this presentation. -/
def ResolutionDiscrepancies (p : M ⟶ X) (s : X ⟶ Spec (CommRingCat.of ℂ))
    (z : δ → M) (α : δ → ℝ) (e : X.functionField ≃+* M.functionField)
    (he : respects_stalks p e) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField) → ℕ → Prop := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  exact fun Q a => 0 < a ∧ ∃ (KX : AlgebraicCycle X ℤ) (KM P : AlgebraicCycle M ℤ),
    IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX ∧
    IsCanonicalDivisorOf (p ≫ s) e (field_pullback_constants p s e he) Q KM ∧
    (∀ x : X, ∃ d, LocalEquation (fun y => (a : ℤ) * KX y) x d) ∧
    PullbackOrders p e (fun y => (a : ℤ) * KX y) P ∧
    (∀ i, -1 < α i) ∧
    ∀ y : M, (KM y : ℝ) = (P y : ℝ) / a + ∑ i, Set.indicator {z i} (fun _ => α i) y

variable [CompactSpace M] [CompactSpace X]

/-- Changing the form keeps the same index, the same resolution and
the given function of discrepancies, including its zero values. -/
theorem resolution_form (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    [LocallyOfFiniteType (p ≫ s)] (res : ResolutionCoordinates p z m)
    (hz : ∀ i, Order.coheight (z i) = 1) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    (α : δ → ℝ) (a : ℕ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q R : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField),
    ResolutionDiscrepancies p s z α e he Q a → ResolutionDiscrepancies p s z α e he R a := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  rintro Q R ⟨ha, KX, KM, P, hX, hM, hl, hp, hα, hd⟩
  rw [multiple_orders_eq s hn a Q KX hX] at hl hp
  obtain ⟨loc, exc⟩ := change_local_form s res hz hn e he a ha Q R
  have hl' (x : X) : ∃ d, LocalEquation (multipleOrders a R) x d := by
    obtain ⟨d, hh⟩ := hl x
    exact ⟨_, loc x d hh⟩
  have hexc (i) : ∃ d, LocalEquation (multipleOrders a R) (p (z i)) d ∧
      α i = (frameOrder e R (z i) : ℝ) - (Scheme.ord (e d) (z i) : ℝ) / a := by
    obtain ⟨d, hh⟩ := hl (p (z i))
    refine ⟨_, loc _ d hh, ?_⟩
    rw [exc i d hh.1, exceptional_coefficient res.distinct hd i,
      frame_at_exceptional hM res.parameters i (hz i), hp.2 _ _ hh]
  have hk (i) : ∃ d, LocalEquation (multipleOrders a R) (p (z i)) d ∧
      -1 < (frameOrder e R (z i) : ℝ) - (Scheme.ord (e d) (z i) : ℝ) / a := by
    obtain ⟨d, hh, eq⟩ := hexc i
    exact ⟨d, hh, (hα i).trans_eq eq⟩
  obtain ⟨KX', KM', P', α', hX', hM', hlR, hp', _, hd'⟩ :=
    (local_order_test s res hz hn e he a ha R).mp ⟨hl', hk⟩
  have same : α' = α := by
    funext i
    obtain ⟨d, hh, eq⟩ := hexc i
    rw [multiple_orders_eq s hn a R KX' hX'] at hp'
    rw [eq, exceptional_coefficient res.distinct hd' i,
      frame_at_exceptional hM' res.parameters i (hz i), hp'.2 _ _ hh]
  subst α'
  exact ⟨ha, KX', KM', P', hX', hM', hlR, hp', hα, hd'⟩

end MMPCheck.Projective
end
