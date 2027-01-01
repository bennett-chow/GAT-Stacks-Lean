/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexSpecialLinearTopology
public import Smoothability.Topology.CoveringGroupLift
public import Smoothability.Topology.CoveringGroupCriterion

/-! # Covering-homomorphism lifts for the actual determinant-one complex group

The covering map is an explicit input. This does not assert that a proposed Clifford-spin
projection is a covering, nor identify any lift with a tangent spin structure.
-/

public section
noncomputable section

open scoped MatrixGroups Topology

namespace Smoothability

/-- Every continuous representation of the actual rank-two complex special linear group
lifts uniquely through a given covering homomorphism. -/
theorem complexSpecialLinear_existsUnique_coveringHomLift
    {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group G] [TopologicalSpace G] (p : E →ₜ* G) (hp : IsCoveringMap p)
    (f : SL(2, ℂ) →ₜ* G) : ∃! F : SL(2, ℂ) →ₜ* E, p.comp F = f := by
  let := complexSpecialLinear_simplyConnectedSpace
  let := complexSpecialLinear_locallyPathConnectedSpace
  exact existsUnique_coveringHomLift p hp f

/-- Local sections and a discrete kernel suffice: the covering property is proved internally. -/
theorem complexSpecialLinear_existsUnique_homLift_of_local_section
    {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (p : E →ₜ* G) [DiscreteTopology p.toMonoidHom.ker]
    (hp : Function.Surjective p) (s : G → E)
    (hc : ContinuousAt s 1) (hs : ∀ᶠ y in 𝓝 (1 : G), p (s y) = y)
    (f : SL(2, ℂ) →ₜ* G) : ∃! F : SL(2, ℂ) →ₜ* E, p.comp F = f :=
  complexSpecialLinear_existsUnique_coveringHomLift p
    (isCoveringMap_hom_of_local_section_discrete_kernel p hp s hc hs) f

end Smoothability
