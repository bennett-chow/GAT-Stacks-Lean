/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.SmallRank
public import Smoothability.LinearAlgebra.IntegralLattice.Perfect

/-! # Short vectors in abstract finite free integral forms -/

public section

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- Every symmetric perfect integral pairing of rank one through four has a nonzero
vector of quadratic value zero, one, or minus one. No sign or parity is assumed. -/
theorem exists_ne_zero_self_zero_or_unit (B : LinearMap.BilinForm ℤ M)
    (hB : B.IsSymm) [B.IsPerfPair] (hd : 0 < Module.finrank ℤ M)
    (h4 : Module.finrank ℤ M ≤ 4) :
    ∃ x : M, x ≠ 0 ∧ (B x x = 0 ∨ B x x = 1 ∨ B x x = -1) := by
  let L := TauCeti.IntegralLattice.ofIntegralForm B hB
  let e := TauCeti.IntegralLattice.ofIntegralForm.carrierIsometry B hB
  have hr : Module.finrank ℤ L = Module.finrank ℤ M := e.toLinearEquiv.finrank_eq.symm
  obtain ⟨y, hy, hn⟩ := L.exists_ne_zero_integralForm_zero_or_unit
    (TauCeti.IntegralLattice.isUnimodular_ofIntegralForm B hB)
    (by omega) (by omega)
  refine ⟨e.symm y, ?_, ?_⟩
  · intro hx
    apply hy
    have h := congrArg e hx
    simpa only [show e (e.symm y) = y from e.toLinearEquiv.apply_symm_apply y, map_zero] using h
  · have hform : B (e.symm y) (e.symm y) = L.integralForm y y := e.symm.map_app y y
    simpa only [hform] using hn

end LinearMap.BilinForm
