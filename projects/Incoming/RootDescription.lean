/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import GenericRootData
import AffineNormalizationBridge
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # The good root description on actual affine complex points -/

open AlgebraicGeometry.AffineComplexCoordinates

namespace MMPCheck

/-- The coordinate homomorphisms and the sections over Spec ℂ correspond
under the fixed equivalence. The parameter used to evaluate each coefficient
is the prescribed normalization map. -/
theorem generic_root_description : GenericRootDescription := by
  intro A _ _ _ _ d g hinj hint
  obtain ⟨L, hL, hC, ι, hι, u, hu, data⟩ := generic_root_data g hinj hint
  refine ⟨L, hL, hC, ι, hι, u, hu, ?_⟩
  intro b hb
  obtain ⟨q, D, hm, hd, hir, hD, sep, root, lift⟩ := data b hb
  refine ⟨q, D, hm, hd, hir, hD, ?_, ?_, ?_⟩
  · intro y hy
    exact sep (MvPolynomial.aeval y) hy
  · intro a
    have h := root (pointAlgEquiv A a)
    rw [comp_pi_eq_aeval] at h
    exact h
  · intro y hy z hz
    obtain ⟨α, ⟨he, hbz⟩, huniq⟩ := lift (MvPolynomial.aeval y) hy z hz
    refine ⟨(pointAlgEquiv A).symm α, ?_, ?_⟩
    · simp only [Equiv.apply_symm_apply, hbz, and_true]
      funext i
      rw [normalizationMap, Equiv.apply_symm_apply]
      have h := AlgHom.congr_fun he (MvPolynomial.X i)
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X] at h
      exact h
    · rintro a ⟨ha, hba⟩
      apply (pointAlgEquiv A).injective
      rw [Equiv.apply_symm_apply]
      apply huniq
      refine ⟨?_, hba⟩
      rw [comp_pi_eq_aeval]
      exact congrArg (MvPolynomial.aeval (R := ℂ)) ha

/-- The sole remaining analytic premise of this route is preconnectedness
of the good root locus, for a monic irreducible polynomial of positive degree. -/
theorem affine_domain_of_root_locus (h : SimpleRootPreconnected) : AffineDomainPreconnected :=
  affine_domain_of_simple_roots generic_root_description h

end MMPCheck
