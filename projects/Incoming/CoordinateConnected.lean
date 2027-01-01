/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import CoordinateSeparation
import NoSplit
import Mathlib.Topology.Connected.Basic

/-! # Preconnectedness of the coordinate fiber from the two layer estimates -/

open Set MvPolynomial

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The only algebraic premise beyond normality and Noetherianity is
the availability of a simultaneous nonvanishing form and the uniform
layer estimates for that form. -/
theorem coordinate_preconnected {R ι : Type*} [CommRing R] [IsNoetherianRing R]
    [IsDomain R] [IsIntegrallyClosed R] [Finite ι] (a : ι → R)
    (I : Ideal R) (hI : I.IsMaximal)
    (chooseForm : ∀ p q : FiberPrime I (Ideal.span (range a)),
      (∃ x ∈ Ideal.span (range a), x ∉ p.vanish 1) →
      (∃ x ∈ Ideal.span (range a), x ∉ q.vanish 1) →
      ∃ (h : R) (d : ℕ), h ∈ Ideal.span (range a) ∧ h ∉ p.vanish 1 ∧ h ∉ q.vanish 1 ∧
        LayerInjective I (Ideal.span (range a)) h d ∧
        LayerSaturated I (Ideal.span (range a)) h d) :
    IsPreconnected (coordinateFiber a I) := by
  apply isPreconnected_closed_iff.mpr
  rintro C D hC hD cov ⟨P, hp⟩ ⟨Q, hq⟩
  by_contra disj
  obtain ⟨i, hi⟩ := coordinate_linear P hI hp.1
  obtain ⟨j, hj⟩ := coordinate_linear Q hI hq.1
  obtain ⟨h, d, hh, h₁, h₂, inj, sat⟩ :=
    chooseForm (coordinatePrime P hI hp.1) (coordinatePrime Q hI hq.1)
      ⟨a i, Ideal.subset_span (mem_range_self i), hi⟩
      ⟨a j, Ideal.subset_span (mem_range_self j), hj⟩
  exact no_split _ _ hh h₁ h₂ inj sat (coordinate_split hI C D hC hD cov disj P Q hp hq)

end MMPCheck
