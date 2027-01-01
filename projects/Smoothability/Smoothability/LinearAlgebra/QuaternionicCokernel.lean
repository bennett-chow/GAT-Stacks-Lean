/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.QuaternionicParity
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Quaternionic parity of the literal operator cokernel -/
public section
noncomputable section
namespace Smoothability

/-- An intertwining conjugate-linear symmetry descends to the actual cokernel.
Only finite dimensionality of that cokernel is needed for its parity. -/
theorem even_finrank_coker_of_conjugateLinear_intertwining
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (D : V →ₗ[ℂ] W) [FiniteDimensional ℂ (W ⧸ D.range)]
    (JV : V →ₛₗ[starRingEnd ℂ] V) (JW : W →ₛₗ[starRingEnd ℂ] W)
    (hcomm : ∀ v, D (JV v) = JW (D v)) (hJW : ∀ w, JW (JW w) = -w) :
    Even (Module.finrank ℂ (W ⧸ D.range)) := by
  let J : (W ⧸ D.range) →ₛₗ[starRingEnd ℂ] (W ⧸ D.range) :=
    D.range.mapQ D.range JW (by
      rintro _ ⟨v, rfl⟩
      exact ⟨JV v, hcomm v⟩)
  apply even_finrank_of_conjugateLinear_sq_neg_id J
  intro u
  refine Submodule.Quotient.induction_on _ u ?_
  intro w
  change (Submodule.Quotient.mk (JW (JW w)) : W ⧸ D.range) =
    -(Submodule.Quotient.mk w : W ⧸ D.range)
  rw [hJW]
  rfl

end Smoothability
