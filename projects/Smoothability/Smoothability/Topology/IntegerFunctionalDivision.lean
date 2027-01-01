/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Data.Int.DivMod

/-! # Divisibility of integral functionals

Pointwise divisibility of an integral linear functional is divisibility in the whole dual
module. This provides the exact integral kernel computation needed for coefficient reduction.
-/

public section

namespace Smoothability

/-- An integral functional whose every value is divisible by `m` is `m` times a functional. -/
theorem integerFunctional_divisible {M : Type*} [AddCommGroup M] [hM : Module ℤ M]
    (m : ℤ) (f : M →ₗ[ℤ] ℤ) (hf : ∀ x, m ∣ f x) :
    ∃ g : M →ₗ[ℤ] ℤ, f = m • g := by
  cases (AddCommGroup.uniqueIntModule (M := M)).uniq hM
  let g : M →ₗ[ℤ] ℤ :=
    { toFun := fun x => f x / m
      map_add' := fun x y => by
        rw [map_add, Int.add_ediv_of_dvd_left (hf x)]
      map_smul' := fun r x => by
        change f (r • x) / m = r * (f x / m)
        rw [f.map_smul]
        exact Int.mul_ediv_assoc r (hf x) }
  refine ⟨g, ?_⟩
  ext x
  exact (Int.mul_ediv_cancel' (hf x)).symm

end Smoothability
