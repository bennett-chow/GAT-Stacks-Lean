/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.OddIndefiniteUniqueness
public import Smoothability.LinearAlgebra.BilinearForm.SignedDiagonal

/-! # The explicit signed standard form of an odd indefinite unimodular lattice -/

public section

namespace TauCeti.IntegralLattice

open LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A unit diagonalization can be ordered into its positive and negative blocks,
whose sizes are the actual inertia indices of the lattice. -/
theorem nonempty_signedDiagonal_isometry_of_unit_diagonalization (L : IntegralLattice V)
    (hL : L.integralForm.HasUnitDiagonalization) :
    Nonempty ((integralSignedDiagonal L.sigPos L.sigNeg).IsometryEquiv L.integralForm) := by
  obtain ⟨n, d, hd, ⟨e⟩⟩ := hL
  let g := unitDiagonalIsometryOfSignCounts (signedDiagonalWeights L.sigPos L.sigNeg) d
    (isUnit_signedDiagonalWeights _ _) hd
    (by simpa only [card_pos_signedDiagonalWeights] using
      L.sigPos_eq_card_pos_of_integral_diagonalization d e)
    (by simpa only [card_neg_signedDiagonalWeights] using
      L.sigNeg_eq_card_neg_of_integral_diagonalization d e)
  exact ⟨g.trans e⟩

/-- Every odd indefinite unimodular integral lattice has actual integral form
`I_p ⊕ -I_q`, with `p` and `q` its positive and negative inertia indices. -/
theorem nonempty_signedDiagonal_isometry_of_odd_indefinite (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hI : L.IsIndefinite) (hE : ¬L.IsEven) :
    Nonempty ((integralSignedDiagonal L.sigPos L.sigNeg).IsometryEquiv L.integralForm) :=
  L.nonempty_signedDiagonal_isometry_of_unit_diagonalization
    (L.hasUnitDiagonalization_of_odd_indefinite hU hI hE)

end TauCeti.IntegralLattice
