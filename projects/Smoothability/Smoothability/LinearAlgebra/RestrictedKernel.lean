/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Finite kernels under an injective commuting domain inclusion -/
public section
namespace Smoothability

/-- A commuting domain inclusion injects the literal restricted kernel into the
full kernel. No finiteness of the ambient section spaces is assumed. -/
theorem finiteDimensional_ker_of_injective_intertwining
    {𝕜 : Type*} [DivisionRing 𝕜]
    {V W V' W' : Type*} [AddCommGroup V] [Module 𝕜 V]
    [AddCommGroup W] [Module 𝕜 W] [AddCommGroup V'] [Module 𝕜 V']
    [AddCommGroup W'] [Module 𝕜 W']
    (D : V →ₗ[𝕜] W) (D' : V' →ₗ[𝕜] W') [FiniteDimensional 𝕜 D'.ker]
    (i : V →ₗ[𝕜] V') (j : W →ₗ[𝕜] W') (hi : Function.Injective i)
    (hcomm : ∀ v, D' (i v) = j (D v)) : FiniteDimensional 𝕜 D.ker := by
  let k : D.ker →ₗ[𝕜] D'.ker := (i.comp D.ker.subtype).codRestrict D'.ker (by
    intro u
    change D' (i (u : V)) = 0
    rw [hcomm, show D (u : V) = 0 from u.property, map_zero])
  apply FiniteDimensional.of_injective k
  intro u v huv
  apply Subtype.ext
  apply hi
  exact congrArg (fun z : D'.ker => (z : V')) huv

end Smoothability
