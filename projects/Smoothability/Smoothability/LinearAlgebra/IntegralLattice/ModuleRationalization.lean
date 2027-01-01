/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.Perfect

/-!
# Rationalization with a supplied integer-module structure

Tau Ceti's pinned `ofIntegralForm` fixes the canonical integer action from the
additive group. Bundled singular cohomology carries its own `Module ℤ` instance.
Uniqueness of that action transports the existing construction, preserving its
form, unit-tensor carrier, and isometry. No new lattice presentation is chosen.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.IntegralLattice.ofIntegralForm

variable {M : Type*} [AddCommGroup M] [m : Module ℤ M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The existing rationalization, transported along uniqueness of the integer action. -/
def withModule (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) :
    IntegralLattice (ℚ ⊗[ℤ] M) := by
  have h : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  cases h
  exact ofIntegralForm B hB

@[simp]
theorem withModule_form (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) :
    (withModule B hB).form = B.baseChange ℚ := by
  have h : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  cases h
  exact ofIntegralForm_form B hB

/-- The carrier remains exactly the image of unit tensors. -/
theorem withModule_carrier (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) :
    (withModule B hB).carrier = LinearMap.range (TensorProduct.mk ℤ ℚ M 1) := by
  have h : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  cases h
  exact ofIntegralForm_carrier B hB

/-- The existing carrier isometry, with the supplied integer action retained. -/
def withModuleIsometry (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) :
    B.IsometryEquiv (withModule B hB).integralForm := by
  have h : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  cases h
  exact carrierIsometry B hB

@[simp]
theorem withModuleIsometry_apply_coe (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm) (x : M) :
    (withModuleIsometry B hB x : ℚ ⊗[ℤ] M) = 1 ⊗ₜ[ℤ] x := by
  have h : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  cases h
  change (carrierIsometry B hB x : ℚ ⊗[ℤ] M) = _
  rw [carrierIsometry_apply, coe_carrierEquiv_apply]

/-- A perfect integral form gives the same unimodular lattice for every integer-module instance. -/
theorem withModule_isUnimodular (B : LinearMap.BilinForm ℤ M) (hB : B.IsSymm)
    [B.IsPerfPair] : (withModule B hB).IsUnimodular := by
  have h : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  cases h
  exact isUnimodular_ofIntegralForm B hB

end TauCeti.IntegralLattice.ofIntegralForm
