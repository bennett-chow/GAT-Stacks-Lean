/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.BilinearForm.SmallRankIsotropy
public import Smoothability.LinearAlgebra.IntegralLattice.Perfect
public import Smoothability.LinearAlgebra.IntegralLattice.IntegralSigns
public import TauCeti.LinearAlgebra.IntegralLattice.Even

/-! # Small-rank classification and isotropy on actual integral lattice carriers -/

public section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The actual pairing of an even unimodular lattice of rank at most four is a
hyperbolic sum over the integers. -/
theorem isIntegrallyHyperbolic_of_even_rank_le_four (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hE : L.IsEven) (h4 : Module.finrank ℤ L ≤ 4) :
    L.integralForm.IsIntegrallyHyperbolic := by
  let := L.isPerfPair_integralForm hU
  exact L.integralForm.isIntegrallyHyperbolic_of_even_rank_le_four L.isSymm_integralForm
    ((L.isEven_iff_of_integralForm_equiv L.integralForm (LinearEquiv.refl ℤ L)
      (fun _ => rfl)).mp hE) h4

/-- The actual pairing of an odd unimodular lattice of rank at most four has an
integral basis with diagonal entries all equal to one or minus one. -/
theorem hasUnitDiagonalization_of_odd_rank_le_four (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hE : ¬L.IsEven) (h4 : Module.finrank ℤ L ≤ 4) :
    L.integralForm.HasUnitDiagonalization := by
  let := L.isPerfPair_integralForm hU
  have hodd : ∃ x : L, Odd (L.integralForm x x) := by
    rw [L.isEven_iff_of_integralForm_equiv L.integralForm (LinearEquiv.refl ℤ L)
      (fun _ => rfl)] at hE
    push Not at hE
    obtain ⟨x, hx⟩ := hE
    exact ⟨x, Int.not_even_iff_odd.mp hx⟩
  exact L.integralForm.hasUnitDiagonalization_of_odd_rank_le_four L.isSymm_integralForm hodd h4

/-- Every indefinite unimodular lattice of rank at most four has a primitive
isotropic vector in its actual integral carrier. No parity assumption is needed. -/
theorem exists_primitive_isotropic_of_rank_le_four (L : IntegralLattice V)
    (hU : L.IsUnimodular) (hI : L.IsIndefinite) (h4 : Module.finrank ℤ L ≤ 4) :
    ∃ e : L, TauCeti.IsPrimitive e ∧ L.integralForm e e = 0 := by
  let := L.isPerfPair_integralForm hU
  obtain ⟨hp, hn⟩ := L.isIndefinite_iff_exists_integral_pos_and_neg.mp hI
  exact L.integralForm.exists_primitive_isotropic_of_rank_le_four L.isSymm_integralForm hp hn h4

end TauCeti.IntegralLattice
