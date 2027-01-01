/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two divisors in the incoming proof.
-/
import FrameChange
import PrincipalOrder

/-! # Simultaneous change of rational frame on the source and resolution

Use the order on M at a prime on M, even if its center is not a prime
divisor on X. Only the local equation is read at the center. The order
of its rational pullback is taken after transport to the field of M.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential

namespace MMPCheck.Projective

variable {X M : Scheme.{0}} [IsIntegral X] [IsIntegral M]
    [IsLocallyNoetherian X] [IsLocallyNoetherian M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Change the basis of rational differentials in both equations used by
`orders_of_cartier_and_discrepancy`. The prescribed discrepancy function,
including its support and all its coefficients, stays fixed. -/
theorem cartier_discrepancy_change
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (p : M ⟶ X) [LocallyOfFiniteType p]
    (Xn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (Mn : ∀ y : M, IsIntegrallyClosed (M.presheaf.stalk y))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    (ℓ : ℕ) (pos : 0 < ℓ) (d : X → X.functionField) (hd : ∀ x, d x ≠ 0)
    (b : M → ℝ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q Q' : Module.Basis ι X.functionField (KaehlerDifferential ℂ X.functionField),
    let f := fun (P : Module.Basis ι X.functionField (KaehlerDifferential ℂ X.functionField))
        (x : X) (u : ι → X.presheaf.stalk x) => P.det fun j =>
      D ℂ X.functionField (algebraMap (X.presheaf.stalk x) X.functionField (u j))
    let k := fun (P : Module.Basis ι X.functionField (KaehlerDifferential ℂ X.functionField))
        (y : M) (u : ι → M.presheaf.stalk y) => e (P.det fun j =>
      D ℂ X.functionField (e.symm (algebraMap (M.presheaf.stalk y) M.functionField (u j))))
    let d' := fun j => Q.det Q' ^ ℓ * d j
    ((∀ x : X, Order.coheight x = 1 →
      Scheme.ord (d' x) x = (ℓ : ℤ) * canonicalOrderAt x (f Q' x)) ∧
     (∀ y : M, Order.coheight y = 1 →
      (canonicalOrderAt y (k Q' y) : ℝ) - (Scheme.ord (e (d' (p y))) y : ℝ) / ℓ = b y)) ↔
    ((∀ x : X, Order.coheight x = 1 →
      Scheme.ord (d x) x = (ℓ : ℤ) * canonicalOrderAt x (f Q x)) ∧
     (∀ y : M, Order.coheight y = 1 →
      (canonicalOrderAt y (k Q y) : ℝ) - (Scheme.ord (e (d (p y))) y : ℝ) / ℓ = b y)) := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q Q' f k d'
  have ha := (Q.isUnit_det Q').ne_zero
  apply and_congr
  · refine forall_congr' fun x => forall_congr' fun hx => ?_
    obtain ⟨g, hg, gen, _⟩ := canonical_order_at_prime s (RingEquiv.refl X.functionField)
      (fun _ => rfl) Q x hx (Xn x)
    have hchange : canonicalOrderAt x (f Q' x) =
        Scheme.ord (Q.det Q') x + canonicalOrderAt x (f Q x) := by
      rw [show f Q' x = fun u => (Q.det Q')⁻¹ * f Q x u from frame_minor_change Q Q' x]
      exact canonical_order_principal x hx (f Q x) hg gen ha
    dsimp only [d']
    rw [hchange, ord_principal_multiple x hx ha (hd x), mul_add, add_right_inj]
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  obtain ⟨g, hg, gen, _⟩ := canonical_order_at_prime (p ≫ s) e
    (field_pullback_constants p s e he) Q y hy (Mn y)
  have hmap : e (Q.det Q') ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
  have hlocal : e (d (p y)) ≠ 0 := (map_ne_zero_iff e e.injective).mpr (hd _)
  have hchange : canonicalOrderAt y (k Q' y) =
      Scheme.ord (e (Q.det Q')) y + canonicalOrderAt y (k Q y) := by
    rw [show k Q' y = fun u => (e (Q.det Q'))⁻¹ * k Q y u from frame_minor_change_map Q Q' e y]
    exact canonical_order_principal y hy (k Q y) hg gen hmap
  have hl : (ℓ : ℝ) ≠ 0 := by positivity
  dsimp only [d']
  rw [hchange, map_mul, map_pow, ord_principal_multiple y hy hmap hlocal]
  push_cast
  have cancel (v w r : ℝ) : v + w - ((ℓ : ℝ) * v + r) / ℓ = w - r / ℓ := by
    field_simp
    ring
  rw [cancel]

end MMPCheck.Projective
end
