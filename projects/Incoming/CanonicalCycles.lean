/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the canonical divisors with the incoming frame.
-/
import CanonicalLine
import CartierChange
import CartierPullback

/-! # Read the two order tests from the supplied divisors

Use an arbitrary cover by local equations of the given Cartier multiple.
Pull it back to the resolution before taking coefficients there. A single
choice of chart at every scheme point works for every rational frame.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory KaehlerDifferential

namespace MMPCheck.Projective

variable {X M : Scheme.{0}} [IsIntegral X] [IsIntegral M]
    [IsLocallyNoetherian X] [IsLocallyNoetherian M] [CompactSpace M]

/-- Start with the canonical cycles of one rational form and its pullback,
a Cartier multiple on X, and the discrepancy equality on M. The equations
returned for any new basis are chosen before any metric or flow. -/
theorem frame_equations_of_canonical_cycles
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (p : M ⟶ X) [LocallyOfFiniteType p]
    (Xn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (Mn : ∀ y : M, IsIntegrallyClosed (M.presheaf.stalk y))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    {J : Type*} (U : J → X.Opens) (d : J → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k →
      ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k)
    (ℓ : ℕ) (hℓ : 0 < ℓ) (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ)
    (hc : ∀ j, ∀ x ∈ U j, Scheme.ord (d j) x = (ℓ : ℤ) * KX x)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (hdisc : let P := (cartier_pullback_cycle p e he U d cover hd ht).exists.choose
      ∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ j, Set.indicator {z j} (fun _ => α j) y)
    (n : ℕ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField),
    IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX →
    IsCanonicalDivisorOf (p ≫ s) e (field_pullback_constants p s e he) Q KM →
    ∃ c : X → J, ∀ Q' : Module.Basis (Fin n) X.functionField
        (KaehlerDifferential ℂ X.functionField),
      let d' := fun j => Q.det Q' ^ ℓ * d (c j)
      (∀ j, j ∈ U (c j) ∧ d' j ≠ 0) ∧
      (∀ j, ∀ x ∈ U (c j), ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d' j = algebraMap (X.presheaf.stalk x) X.functionField u * d' x) ∧
      (∀ x : X, Order.coheight x = 1 →
        Scheme.ord (d' x) x = (ℓ : ℤ) * canonicalOrderAt x
          (fun u : Fin n → X.presheaf.stalk x => Q'.det fun j =>
            D ℂ X.functionField (algebraMap (X.presheaf.stalk x) X.functionField (u j)))) ∧
      (∀ y : M, Order.coheight y = 1 →
        (canonicalOrderAt y (fun u : Fin n → M.presheaf.stalk y => e (Q'.det fun j =>
          D ℂ X.functionField
            (e.symm (algebraMap (M.presheaf.stalk y) M.functionField (u j))))) : ℝ) -
          (Scheme.ord (e (d' (p y))) y : ℝ) / ℓ =
            ∑ j, Set.indicator {z j} (fun _ => α j) y) := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q hX hM
  have xord := ((canonical_divisor_iff s _ _ Q Xn KX).mp hX).2
  have mord := ((canonical_divisor_iff (p ≫ s) e _ Q Mn KM).mp hM).2
  have hp := (cartier_pullback_cycle p e he U d cover hd ht).exists.choose_spec
  obtain ⟨c, hcov, hunit⟩ := cartier_centers U d cover hd ht
  refine ⟨c, ?_⟩
  intro Q' d'
  refine ⟨fun j => ⟨(hcov j).1, mul_ne_zero
    (pow_ne_zero ℓ (Q.isUnit_det Q').ne_zero) (hd _)⟩, ?_, ?_⟩
  · intro j x hx
    obtain ⟨u, hu, heq⟩ := hunit (c j) x hx
    refine ⟨u, hu, ?_⟩
    dsimp only [d']
    rw [heq, mul_left_comm]
  apply (cartier_discrepancy_change s p Xn Mn e he ℓ hℓ (fun x => d (c x))
    (fun x => hd (c x)) (fun y => ∑ j, Set.indicator {z j} (fun _ => α j) y) Q Q').mpr
  constructor
  · intro x hx
    exact (hc (c x) x (hcov x).1).trans (congrArg ((ℓ : ℤ) * ·) (xord x hx))
  intro y hy
  have h := hdisc y
  rw [hp.2 (c (p y)) y (hcov _).1, mord y hy] at h
  exact sub_eq_iff_eq_add'.mpr h

end MMPCheck.Projective
end
