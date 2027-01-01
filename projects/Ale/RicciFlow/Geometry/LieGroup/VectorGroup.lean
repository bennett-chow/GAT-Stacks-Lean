/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.AdjointKernel
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Vector groups and abelian Lie algebra integration

A real normed vector space, written multiplicatively using the standard type
synonym, is an actual smooth group. For an abelian Lie algebra its identity
tangent Lie algebra is canonically the original Lie algebra. This constructs
the abelian base case for integration, with actual contractibility.
-/

noncomputable section
open scoped Manifold ContDiff

namespace Multiplicative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance instChartedSpaceVectorGroup : ChartedSpace E (Multiplicative E) :=
  inferInstanceAs (ChartedSpace E E)

instance instIsManifoldVectorGroup {n : ℕ∞ω} :
    IsManifold 𝓘(ℝ, E) n (Multiplicative E) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, E) n E)

instance instLieGroupVectorGroup {n : ℕ∞ω} :
    LieGroup 𝓘(ℝ, E) n (Multiplicative E) where
  contMDiff_mul := by
    change ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) n (fun p : E × E => p.1 + p.2)
    exact contMDiff_fst.add contMDiff_snd
  contMDiff_inv := by
    change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) n (fun x : E => -x)
    exact contMDiff_id.neg

instance instContractibleSpaceVectorGroup : ContractibleSpace (Multiplicative E) :=
  inferInstanceAs (ContractibleSpace E)

/-- The underlying vector space is the actual tangent space of its vector
group at the identity. -/
def tangentVectorEquiv : E ≃L[ℝ] GroupLieAlgebra 𝓘(ℝ, E) (Multiplicative E) :=
  ContinuousLinearEquiv.refl ℝ E

@[simp] theorem tangentVectorEquiv_apply (x : E) : tangentVectorEquiv x = x := rfl

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsLieAbelian L] [c : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := c.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)

/-- Every finite-dimensional abelian real Lie algebra is the canonical tangent
Lie algebra of its actual contractible vector group. -/
def tangentVectorLieEquiv : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, L) (Multiplicative L) where
  __ := (tangentVectorEquiv (E := L)).toLinearEquiv
  map_lie' := by
    intro x y
    let _ : IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, L) (Multiplicative L)) :=
      LieGroup.isLieAbelian_of_isMulCommutative
    rw [LieModule.IsTrivial.trivial x y]
    change (0 : GroupLieAlgebra 𝓘(ℝ, L) (Multiplicative L)) =
      ⁅tangentVectorEquiv x, tangentVectorEquiv y⁆
    exact (LieModule.IsTrivial.trivial _ _).symm

@[simp] theorem tangentVectorLieEquiv_apply (x : L) : tangentVectorLieEquiv x = x := rfl

end Multiplicative
