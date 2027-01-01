/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.OddIndefiniteClassification
public import Smoothability.LinearAlgebra.IntegralLattice.DiagonalSignature
public import Smoothability.LinearAlgebra.IntegralLattice.Inertia
public import Smoothability.LinearAlgebra.BilinearForm.UnitDiagonalUniqueness

/-! # Integral uniqueness of odd indefinite unimodular lattices -/

public section

namespace TauCeti.IntegralLattice

open LinearMap.BilinForm

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Unit-diagonal lattices with the same positive and negative indices are integrally isometric. -/
theorem nonempty_isometry_of_unit_diagonalizations (L : IntegralLattice V)
    (M : IntegralLattice W) (hL : L.integralForm.HasUnitDiagonalization)
    (hM : M.integralForm.HasUnitDiagonalization) (hp : L.sigPos = M.sigPos)
    (hn : L.sigNeg = M.sigNeg) : Nonempty (Isometry L M) := by
  classical
  obtain ⟨n, d, hd, ⟨e⟩⟩ := hL
  obtain ⟨m, d', hd', ⟨f⟩⟩ := hM
  have hpos := (L.sigPos_eq_card_pos_of_integral_diagonalization d e).symm.trans
    (hp.trans (M.sigPos_eq_card_pos_of_integral_diagonalization d' f))
  have hneg := (L.sigNeg_eq_card_neg_of_integral_diagonalization d e).symm.trans
    (hn.trans (M.sigNeg_eq_card_neg_of_integral_diagonalization d' f))
  let g := e.symm.trans ((unitDiagonalIsometryOfSignCounts d d' hd hd' hpos hneg).trans f)
  exact ⟨Isometry.ofCarrierEquiv g.toLinearEquiv (fun x y => g.map_app y x)⟩

/-- Odd indefinite unimodular integral lattices are determined by their two inertia indices. -/
theorem nonempty_isometry_of_odd_indefinite (L : IntegralLattice V) (M : IntegralLattice W)
    (hLU : L.IsUnimodular) (hLI : L.IsIndefinite) (hLE : ¬L.IsEven)
    (hMU : M.IsUnimodular) (hMI : M.IsIndefinite) (hME : ¬M.IsEven)
    (hp : L.sigPos = M.sigPos) (hn : L.sigNeg = M.sigNeg) : Nonempty (Isometry L M) :=
  L.nonempty_isometry_of_unit_diagonalizations M
    (L.hasUnitDiagonalization_of_odd_indefinite hLU hLI hLE)
    (M.hasUnitDiagonalization_of_odd_indefinite hMU hMI hME) hp hn

/-- Rank and integer signature classify odd indefinite unimodular lattices up to
actual integral lattice isometry. -/
theorem nonempty_isometry_of_odd_indefinite_rank_signatureNumber
    (L : IntegralLattice V) (M : IntegralLattice W)
    (hLU : L.IsUnimodular) (hLI : L.IsIndefinite) (hLE : ¬L.IsEven)
    (hMU : M.IsUnimodular) (hMI : M.IsIndefinite) (hME : ¬M.IsEven)
    (hr : Module.finrank ℤ L = Module.finrank ℤ M)
    (hs : L.signatureNumber = M.signatureNumber) : Nonempty (Isometry L M) := by
  let : L.IsNondegenerate := ⟨hLU.nondegenerate⟩
  let : M.IsNondegenerate := ⟨hMU.nondegenerate⟩
  obtain ⟨hp, hn⟩ := L.inertia_eq_of_rank_signatureNumber_eq M hr hs
  exact L.nonempty_isometry_of_odd_indefinite M hLU hLI hLE hMU hMI hME hp hn

end TauCeti.IntegralLattice
