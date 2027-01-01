/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Group.NormalOrbitQuotient
import Mathlib.Topology.Covering.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import RicciFlow.Topology.GroupAction.FiniteQuotient

/-! # Finite normal intermediate covers of actual orbit spaces

The map from normal-subgroup orbits to ambient-group orbits is a quotient
covering map for the actual finite quotient-group action. Its fibers have
cardinality equal to the subgroup index. No covering map is supplied as input.
-/

open Topology
namespace MulAction
variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  (S : Subgroup G) [S.Normal] [ContinuousConstSMul G X]

instance normalOrbit_continuousConstSMul : ContinuousConstSMul G (orbitRel.Quotient S X) where
  continuous_const_smul g := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_quotient_mk'.comp (continuous_const_smul g)

instance quotientNormalOrbit_continuousConstSMul :
    ContinuousConstSMul (G ⧸ S) (orbitRel.Quotient S X) where
  continuous_const_smul g := by
    induction g using Quotient.inductionOn with | h g =>
    exact continuous_const_smul g

omit [S.Normal] [ContinuousConstSMul G X] in
/-- The orbit-space projection has the actual quotient topology. -/
theorem isQuotientMap_orbitQuotientToAmbient :
    IsQuotientMap (orbitQuotientToAmbient (X := X) S) :=
  isQuotientMap_quotient_mk'.of_comp_isQuotientMap isQuotientMap_quotient_mk'

/-- Finite-index normal intermediate quotients preserve compactness of the base.
This fact does not need freeness or proper discontinuity of the original action. -/
theorem compactSpace_normalOrbitQuotient [S.FiniteIndex]
    [CompactSpace (orbitRel.Quotient G X)] : CompactSpace (orbitRel.Quotient S X) :=
  (isQuotientMap_orbitQuotientToAmbient S).compactSpace_of_finite_group
    (orbitQuotientToAmbient_eq_iff S)

variable [ProperlyDiscontinuousSMul G X] [IsCancelSMul G X]
  [LocallyCompactSpace X] [T2Space X] [S.FiniteIndex]

/-- The normal-subgroup orbit projection is a genuine quotient covering map. -/
theorem isQuotientCoveringMap_orbitQuotientToAmbient :
    IsQuotientCoveringMap (orbitQuotientToAmbient (X := X) S) (G ⧸ S) := by
  let : ContinuousConstSMul S X := ⟨fun s => continuous_const_smul (s : G)⟩
  let : LocallyCompactSpace (orbitRel.Quotient S X) :=
    (isOpenQuotientMap_quotientMk (Γ := S) (T := X)).locallyCompactSpace
  exact (isQuotientMap_orbitQuotientToAmbient S).isQuotientCoveringMap_of_properlyDiscontinuousSMul
    (orbitQuotientToAmbient_eq_iff S _ _)

/-- Every actual fiber has exactly the subgroup index as its cardinality. -/
theorem card_fiber_orbitQuotientToAmbient (y : orbitRel.Quotient G X) :
    Nat.card ((orbitQuotientToAmbient (X := X) S) ⁻¹' {y}) = S.index := by
  let hp := isQuotientCoveringMap_orbitQuotientToAmbient (X := X) S
  obtain ⟨x, hx⟩ := hp.surjective y
  exact (Nat.card_congr (hp.fiberEquivGroup ⟨x, hx⟩)).trans S.index_eq_card.symm

end MulAction
