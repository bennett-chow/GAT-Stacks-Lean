/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import AffineNormalization
import AffineDomainTransfer
import SeparatingPrimitive
import SimpleRootLocus

/-! # Reduce affine connectedness to the generic root description and simple root cover

The first input is purely algebraic. Its finite family u is intended to be
the restrictions of the generic field embeddings. The second input is
ordinary preconnectedness of the full simple root locus of an irreducible
monic polynomial. All topology comparisons use actual over-base points.
-/

open Set AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck

/-- A finite integral coordinate extension has finitely many generic
embeddings. Any b separating them gives all points as simple roots off
one proper hypersurface. The global root equation also holds over that
hypersurface, without requiring uniqueness there. -/
def GenericRootDescription : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.FiniteType ℂ A]
    {d : ℕ} (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A),
    Function.Injective g → g.toRingHom.IsIntegral →
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (ι : Type) (_ : Finite ι)
      (u : ι → A →ₐ[ℂ] L), Function.Injective u ∧
    ∀ b : A, Function.Injective (fun i => u i b) →
    ∃ (q : Polynomial (MvPolynomial (Fin d) ℂ)) (D : MvPolynomial (Fin d) ℂ),
      q.Monic ∧ 0 < q.natDegree ∧ Irreducible q ∧ D ≠ 0 ∧
      (∀ y ∈ normalizationOpen D, (atBase q y).Separable) ∧
      (∀ a : Point A, (atBase q (normalizationMap g a)).IsRoot (pointAlgEquiv A a b)) ∧
      ∀ y ∈ normalizationOpen D, ∀ z, (atBase q y).IsRoot z →
        ∃! a : Point A, normalizationMap g a = y ∧ pointAlgEquiv A a b = z

/-- One primitive coordinate is selected after both labels, so that the
same good locus has both labels in its ordinary closure. -/
theorem affine_domain_of_simple_roots
    (alg : GenericRootDescription) (analytic : SimpleRootPreconnected) :
    AffineDomainPreconnected := by
  intro A _ _ _ n r P
  let := affineTopology P
  have : Algebra.FinitePresentation ℂ A := P.finitePresentation_of_isFinite
  obtain ⟨d, g, ginj, gint, ht, finite, proper⟩ := affine_normalization P
  obtain ⟨L, hL, hC, ι, hι, u, hu, forms⟩ := alg g ginj gint
  let t := normalizationMap g
  apply preconnected_of_pairwise_closures
  intro x y
  let T : Set (Point A) := (t ⁻¹' {t x}) ∪ (t ⁻¹' {t y})
  have : Finite T := ((finite (t x)).union (finite (t y))).to_subtype
  let v : T → A →ₐ[ℂ] ℂ := fun i => pointAlgEquiv A i.val
  have hv : Function.Injective v := (pointAlgEquiv A).injective.comp Subtype.val_injective
  obtain ⟨b, hgeneric, hmarks⟩ := simultaneous_separation u v hu hv
  let w : Point A → ℂ := fun a => pointAlgEquiv A a b
  have hw : Continuous w := evaluation_continuous P b
  have sep (z : Point A) (hz : z ∈ T) (a : Point A) (ha : t a = t z)
      (he : w a = w z) : a = z := by
    have hm : a ∈ T := by
      change t a = t x ∨ t a = t y
      rw [ha]
      exact hz
    exact congrArg Subtype.val (hmarks (a₁ := ⟨a, hm⟩) (a₂ := ⟨z, hz⟩) he)
  obtain ⟨q, D, hm, hr, hirr, hD, hs, root, lift⟩ := forms b hgeneric
  have hc := analytic q hm hr hirr D hD hs
  refine ⟨t ⁻¹' normalizationOpen D,
    good_preimage_preconnected t w ht hw proper q D root lift hc, ?_, ?_⟩
  · exact good_preimage_closure t w ht hw proper q D root lift hm hr hD x
      (sep x (Or.inl rfl))
  · exact good_preimage_closure t w ht hw proper q D root lift hm hr hD y
      (sep y (Or.inr rfl))

end MMPCheck
