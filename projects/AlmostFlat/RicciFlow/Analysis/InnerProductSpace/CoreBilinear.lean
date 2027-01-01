/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inner-product cores as continuous bilinear forms

An explicit positive core on a finite-dimensional real normed space defines a
continuous bilinear form for the existing topology. No ambient norm instance is
replaced, and the given norm need not be the norm induced by the core.
-/

noncomputable section
namespace InnerProductSpace.Core

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Bundle an explicit core in the existing finite-dimensional topology. -/
def toContinuousBilinForm (c : InnerProductSpace.Core ℝ V) : V →L[ℝ] V →L[ℝ] ℝ := by
  letI : InnerProductSpace.Core ℝ V := c
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ c.inner c.add_left
    (fun r x y => by simpa only [conj_trivial, smul_eq_mul] using c.smul_left x y r)
    (fun x y z => inner_add_right x y z)
    (fun r x y => inner_smul_right x y)
  exact LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

@[simp]
theorem toContinuousBilinForm_apply (c : InnerProductSpace.Core ℝ V) (v w : V) :
    c.toContinuousBilinForm v w = c.inner v w := rfl

/-- Strict positivity is retained by the continuous bundling. -/
theorem toContinuousBilinForm_pos (c : InnerProductSpace.Core ℝ V)
    {v : V} (hv : v ≠ 0) : 0 < c.toContinuousBilinForm v v := by
  have hn : 0 ≤ c.inner v v := by simpa using c.re_inner_nonneg v
  exact lt_of_le_of_ne hn (fun h => hv (c.definite v h.symm))

end InnerProductSpace.Core
