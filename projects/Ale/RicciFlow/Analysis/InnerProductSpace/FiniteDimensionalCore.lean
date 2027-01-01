/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Positive inner-product cores from finite bases

This construction is algebraic. It imposes no compatibility condition on any
pre-existing norm; continuity in a finite-dimensional topology is supplied
separately by `InnerProductSpace.Core.toContinuousBilinForm`.
-/

noncomputable section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Pull back the Euclidean inner product through the coordinate equivalence of
a finite basis, without installing a new norm on the original vector space. -/
@[instance_reducible]
def Module.Basis.innerProductCore {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ V) :
    InnerProductSpace.Core ℝ V := by
  let e : V ≃ₗ[ℝ] EuclideanSpace ℝ ι := b.equivFun.trans
    (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv
  exact {
    inner := fun v w => inner ℝ (e v) (e w)
    conj_inner_symm := fun v w => inner_conj_symm (e v) (e w)
    re_inner_nonneg := fun v => inner_self_nonneg
    add_left := fun u v w => by simp only [map_add, inner_add_left]
    smul_left := fun u v r => by simp only [map_smul, inner_smul_left]
    definite := fun v hv => e.injective ((inner_self_eq_zero.mp hv).trans e.map_zero.symm) }

/-- A finite-dimensional real vector space admits a positive inner-product core,
including the zero-dimensional case. -/
@[instance_reducible]
def FiniteDimensional.innerProductCore [FiniteDimensional ℝ V] :
    InnerProductSpace.Core ℝ V := (Module.finBasis ℝ V).innerProductCore
