/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of rational forms in the resolution witness.
-/
import LocalOrderTest
import PrincipalOrder

/-! # Change the rational form before choosing the metric

At a prime on the resolution only its own stalk must be integrally
closed. Its center on the source need not be a prime.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective
variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X]
  {δ : Type*} {z : δ → M} {m n : ℕ} {p : M ⟶ X}

omit [IsLocallyNoetherian X] in
/-- The order of the new form is the order of the old form plus the
order of their ratio in the function field of the model in question. -/
theorem frame_order_change_at [Algebra ℂ X.functionField]
    (s : M ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (e : X.functionField ≃+* M.functionField)
    (he : ∀ c : ℂ, e (algebraMap ℂ X.functionField c) =
      M.presheaf.germ ⊤ (genericPoint M) (by simp) (baseSection s c))
    (Q R : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField))
    (y : M) (hy : Order.coheight y = 1) (hn : IsIntegrallyClosed (M.presheaf.stalk y)) :
    frameOrder e R y = Scheme.ord (e (Q.det R)) y + frameOrder e Q y := by
  obtain ⟨g, hg, gen, _⟩ := canonical_order_at_prime s e he Q y hy hn
  unfold frameOrder
  rw [frame_minor_change_map Q R e y]
  exact canonical_order_principal y hy _ hg gen ((map_ne_zero e).mpr (Q.isUnit_det R).ne_zero)

/-- Change both forms by the same rational factor. The local functions
acquire its indicated power and the discrepancy at every exceptional
prime is unchanged. -/
theorem change_local_form (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    [LocallyOfFiniteType (p ≫ s)] (res : ResolutionCoordinates p z m)
    (hz : ∀ i, Order.coheight (z i) = 1) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q R : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField),
    (∀ x d, LocalEquation (multipleOrders ℓ Q) x d →
      LocalEquation (multipleOrders ℓ R) x (Q.det R ^ ℓ * d)) ∧
    ∀ i, ∀ d : X.functionField, d ≠ 0 →
      (frameOrder e R (z i) : ℝ) - (Scheme.ord (e (Q.det R ^ ℓ * d)) (z i) : ℝ) / ℓ =
      (frameOrder e Q (z i) : ℝ) - (Scheme.ord (e d) (z i) : ℝ) / ℓ := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q R
  have ha := (Q.isUnit_det R).ne_zero
  constructor
  · rintro x d ⟨hd, U, hx, ho⟩
    refine ⟨mul_ne_zero (pow_ne_zero _ ha) hd, U, hx, ?_⟩
    intro y hy hcod
    rw [ord_principal_multiple y hcod ha hd ℓ, ho _ hy hcod]
    simp only [multipleOrders, ite_eq_left hcod,
      frame_order_change_at s (RingEquiv.refl X.functionField) (fun _ => rfl) Q R y hcod (hn y),
      RingEquiv.refl_apply, mul_add]
  intro i d hd
  have := LocallyOfFiniteType.jacobsonSpace (p ≫ s)
  have hmap := (map_ne_zero e).mpr ha
  have hlocal := (map_ne_zero e).mpr hd
  rw [frame_order_change_at (p ≫ s) e (field_pullback_constants p s e he) Q R (z i)
    (hz i) (exceptional_normal res.parameters i), map_mul, map_pow,
    ord_principal_multiple (z i) (hz i) hmap hlocal ℓ]
  push_cast
  have hl : (ℓ : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end MMPCheck.Projective
end
