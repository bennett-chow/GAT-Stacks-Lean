/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu scalar frame.
-/
import CanonicalOrder

/-! # The two order clauses with the function field returned by the application -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing KaehlerDifferential

namespace MMPCheck.Projective

variable {X M : Scheme.{0}} [IsIntegral X] [IsIntegral M]
    [IsLocallyNoetherian X] [IsLocallyNoetherian M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For the local equations of the Cartier multiple, use its divisor on X
and the discrepancy formula on M. The center p x can have any codimension.
The conclusion is the last two conjuncts of nativeDiscPointKltFrame. -/
theorem orders_of_cartier_and_discrepancy
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (p : M ⟶ X) [LocallyOfFiniteType p]
    (Xn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (Mn : ∀ y : M, IsIntegrallyClosed (M.presheaf.stalk y))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (ℓ : ℕ) (pos : 0 < ℓ) (d : X → X.functionField) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ (Q : Module.Basis ι X.functionField (KaehlerDifferential ℂ X.functionField)),
    let f := fun (x : X) (u : ι → X.presheaf.stalk x) => Q.det fun j =>
      D ℂ X.functionField (algebraMap (X.presheaf.stalk x) X.functionField (u j))
    let h := fun (y : M) (u : ι → M.presheaf.stalk y) => e (Q.det fun j =>
      D ℂ X.functionField (e.symm (algebraMap (M.presheaf.stalk y) M.functionField (u j))))
    (∀ x : X, Order.coheight x = 1 →
      Scheme.ord (d x) x = (ℓ : ℤ) * canonicalOrderAt x (f x)) →
    (∀ y : M, Order.coheight y = 1 →
      (canonicalOrderAt y (h y) : ℝ) - (Scheme.ord (e (d (p y))) y : ℝ) / ℓ =
        ∑ j, Set.indicator {z j} (fun _ => α j) y) →
    (∀ x : X, Order.coheight x = 1 →
      let A := X.presheaf.stalk x
      let δx := fun u : ι → A => Q.det fun l => D ℂ X.functionField
        (algebraMap A X.functionField (u l))
      ∃ g : X.functionField, g ≠ 0 ∧
        Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
        (ℓ : ℝ) * Scheme.ord g⁻¹ x = (Scheme.ord (d x) x : ℝ)) ∧
    ∀ x : M, Order.coheight x = 1 →
      let A := M.presheaf.stalk x
      let δx := fun u : ι → A => e (Q.det fun l => D ℂ X.functionField
        (e.symm (algebraMap A M.functionField (u l))))
      ∃ g : M.functionField, g ≠ 0 ∧
        Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
        (ℓ : ℝ) * Scheme.ord g⁻¹ x =
          (Scheme.ord (e (d (p x))) x : ℝ) +
            ℓ * ∑ j, Set.indicator {z j} (fun _ => α j) x := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q f h cartier discrepancy
  constructor
  · intro x hx
    obtain ⟨g, hg, gen, value⟩ := canonical_order_at_prime s (RingEquiv.refl X.functionField)
      (fun _ => rfl) Q x hx (Xn x)
    refine ⟨g, hg, gen, ?_⟩
    change Scheme.ord g⁻¹ x = canonicalOrderAt x (f x) at value
    rw [value, cartier x hx]
    simp
  intro y hy
  obtain ⟨g, hg, gen, value⟩ := canonical_order_at_prime (p ≫ s) e
    (field_pullback_constants p s e he) Q y hy (Mn y)
  refine ⟨g, hg, gen, ?_⟩
  change Scheme.ord g⁻¹ y = canonicalOrderAt y (h y) at value
  rw [value, ← discrepancy y hy]
  have : (ℓ : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end MMPCheck.Projective
end
