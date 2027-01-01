/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.EvenIndefiniteUniqueness
public import Smoothability.LinearAlgebra.IntegralLattice.OddIndefiniteNormalForm

/-! # Rank, signature, and parity classify indefinite unimodular integral lattices -/

public section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Restriction of an ambient lattice isometry is an isometry of the actual integral forms. -/
def Isometry.integralFormIsometryEquiv {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : L.integralForm.IsometryEquiv M.integralForm where
  toLinearEquiv := e.carrierEquiv
  map_app' x y := e.carrierEquiv_map_integralForm x y

/-- Full integral classification in the indefinite unimodular case. The invariant
comparison includes parity; the conclusion is an actual integral lattice isometry. -/
theorem nonempty_isometry_iff_of_indefinite_unimodular
    (L : IntegralLattice V) (M : IntegralLattice W)
    (hLU : L.IsUnimodular) (hLI : L.IsIndefinite)
    (hMU : M.IsUnimodular) (hMI : M.IsIndefinite) :
    Nonempty (Isometry L M) ↔ Module.finrank ℤ L = Module.finrank ℤ M ∧
      L.signatureNumber = M.signatureNumber ∧ (L.IsEven ↔ M.IsEven) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.finrank_carrier_eq, e.signatureNumber_eq, e.isEven_iff⟩
  · rintro ⟨hr, hs, he⟩
    by_cases hLE : L.IsEven
    · exact L.nonempty_isometry_of_even_indefinite_rank_signatureNumber M
        hLU hLI hLE hMU hMI (he.mp hLE) hr hs
    · exact L.nonempty_isometry_of_odd_indefinite_rank_signatureNumber M
        hLU hLI hLE hMU hMI (fun hME => hLE (he.mpr hME)) hr hs

end TauCeti.IntegralLattice
