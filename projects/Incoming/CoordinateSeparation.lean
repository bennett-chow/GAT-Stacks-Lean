/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import CoordinateForms
import ProjectiveSeparation
import Mathlib.RingTheory.Polynomial.Basic

/-! # From two actual points in a separation to SplitForms

Project the two homogeneous ideals to the degree of a power of the
irrelevant ideal contained in their sum. Images of mixed products vanish
modulo I A^(2n) in that same presentation.
-/

open Set MvPolynomial

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R ι : Type*} [CommRing R] [IsNoetherianRing R] [Finite ι]

/-- The first-order separation used by the scalar argument. -/
theorem coordinate_split {a : ι → R} {I : Ideal R} (hI : I.IsMaximal)
    (C D : Set (ProjectiveSpectrum (homogeneousSubmodule ι R)))
    (hC : IsClosed C) (hD : IsClosed D) (cov : coordinateFiber a I ⊆ C ∪ D)
    (disj : ¬(coordinateFiber a I ∩ (C ∩ D)).Nonempty)
    (P Q : ProjectiveSpectrum (homogeneousSubmodule ι R))
    (hp : P ∈ coordinateFiber a I ∩ C) (hq : Q ∈ coordinateFiber a I ∩ D) :
    SplitForms (coordinatePrime P hI hp.1) (coordinatePrime Q hI hq.1) 1 := by
  obtain ⟨n, J, L, hj, hl, hpj, hql, mixed, cover⟩ :=
    separating_homogeneous_ideals (fiberEquations a I) (equations_homogeneous a I)
      C D hC hD cov disj P Q hp hq
  refine ⟨n, formImage a J n, formImage a L n, ?_,
    formImage_mono a hpj n, formImage_mono a hql n, ?_⟩
  · rw [← formImage_sup a hj hl n]
    apply formImage_of_irrelevant_power
    rwa [vars_eq_irrelevant]
  rw [pow_one]
  exact (formImage_mul a J L n n).trans
    ((formImage_mono a mixed (n + n)).trans (formImage_equations a I _))

end MMPCheck
