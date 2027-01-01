/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.GroupAction.DiscreteOrbitAction
import RicciFlow.Geometry.LieGroup.SemidirectProduct
import RicciFlow.Algebra.Group.AffineAction

/-! # Actual discreteness of a proper free affine subgroup

The semidirect product has its actual product topology. Evaluation at the
identity is its left coordinate, hence continuous for any topology on the
automorphism factor. Properness and freeness force the subgroup to be discrete
in the induced ambient topology; no discrete topology is assigned to it.
-/

namespace SemidirectProduct
variable {N A : Type*} [Group N] [Group A]
  [TopologicalSpace N] [TopologicalSpace A] [T2Space N] [LocallyCompactSpace N]
  {ρ : A →* MulAut N} (Γ : Subgroup (N ⋊[ρ] A))
  [ContinuousConstSMul Γ N] [ProperlyDiscontinuousSMul Γ N] [IsCancelSMul Γ N]

/-- A proper free affine subgroup is discrete for the actual product
topology on the ambient semidirect product, for any topology on its second factor. -/
theorem discreteTopology_affineSubgroup : DiscreteTopology Γ := by
  apply ProperlyDiscontinuousSMul.discreteTopology_of_continuous_orbitMap (1 : N)
  have hleft : Continuous (fun a : N ⋊[ρ] A => a.left) :=
    continuous_fst.comp (homeomorphProd ρ).continuous
  change Continuous (fun a : Γ => (a : N ⋊[ρ] A).left * ρ (a : N ⋊[ρ] A).right 1)
  simpa only [map_one, mul_one, Function.comp_def] using hleft.comp continuous_subtype_val

end SemidirectProduct
