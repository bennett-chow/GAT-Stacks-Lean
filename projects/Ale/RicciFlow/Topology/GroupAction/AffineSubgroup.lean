/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Group.AffineAction
import RicciFlow.Topology.GroupAction.ProperlyDiscontinuous
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup

/-! # The discrete translation subgroup of a proper affine action -/

namespace SemidirectProduct
variable {G A : Type*} [Group G] [Group A] {ρ : A →* MulAut G}
  [TopologicalSpace G] (Γ : Subgroup (G ⋊[ρ] A)) [ProperlyDiscontinuousSMul Γ G]

/-- Pure translations inherit proper discontinuity from the actual affine subgroup. -/
instance translationSubgroup_properlyDiscontinuousSMul :
    ProperlyDiscontinuousSMul (translationSubgroup Γ) G :=
  ProperlyDiscontinuousSMul.of_injective (translationKernelEquiv Γ).symm
    (translationKernelEquiv Γ).symm.injective (fun a x => by
      simpa only [MulEquiv.apply_symm_apply] using
        (translationKernelEquiv_smul Γ ((translationKernelEquiv Γ).symm a) x).symm)

/-- The pure translations are discrete in the topology inherited from the Lie group. -/
theorem discreteTopology_translationSubgroup [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] : DiscreteTopology (translationSubgroup Γ) :=
  (translationSubgroup Γ).discreteTopology_of_properlyDiscontinuousSMul

end SemidirectProduct
