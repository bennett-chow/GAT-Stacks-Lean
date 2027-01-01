/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Perfect integral forms and unimodular rationalized lattices

The comparison uses the canonical unit-tensor carrier isometry. It does not
replace the supplied bilinear form by an unrelated lattice presentation.
-/

public section

namespace TauCeti.IntegralLattice

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Rationalizing a perfect integral pairing gives a nondegenerate rational form. -/
theorem isNondegenerate_ofIntegralForm (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm)
    [B.IsPerfPair] : (ofIntegralForm B hB).IsNondegenerate := by
  constructor
  rw [ofIntegralForm_form]
  exact (show B.Nondegenerate from
    ⟨LinearMap.IsPerfPair.separatingLeft inferInstance,
      LinearMap.IsPerfPair.separatingRight inferInstance⟩).baseChange_of_isLocalization
        ℚ (nonZeroDivisors ℤ)

/-- Perfectness of the original integral form makes its actual rationalized lattice unimodular. -/
theorem isUnimodular_ofIntegralForm (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm)
    [B.IsPerfPair] : (ofIntegralForm B hB).IsUnimodular := by
  let := isNondegenerate_ofIntegralForm B hB
  let e := ofIntegralForm.carrierIsometry B hB
  have hp : (ofIntegralForm B hB).integralForm.IsPerfPair :=
    LinearMap.IsPerfPair.congr B e.toLinearEquiv.symm e.toLinearEquiv.symm _ (by
      ext x y
      exact e.map_app y x)
  exact (isUnimodular_iff_integralForm_bijective _).mpr hp.bijective_left

/-- The integral pairing of a unimodular lattice is perfect on its actual carrier. -/
theorem isPerfPair_integralForm {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : IntegralLattice V) (hU : L.IsUnimodular) : L.integralForm.IsPerfPair := by
  let : L.IsNondegenerate := ⟨hU.nondegenerate⟩
  exact LinearMap.IsPerfPair.of_bijective L.integralForm
    ((L.isUnimodular_iff_integralForm_bijective).mp hU)

end TauCeti.IntegralLattice
