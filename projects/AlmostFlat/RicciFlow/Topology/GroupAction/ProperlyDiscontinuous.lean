/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Restricting proper discontinuity and discrete translation subgroups -/

open Set Filter Topology

/-- Proper discontinuity pulls back along an injective map intertwining the actions.
No topology on either acting set is required. -/
theorem ProperlyDiscontinuousSMul.of_injective
    {G K X : Type*} [TopologicalSpace X] [SMul G X] [SMul K X]
    [ProperlyDiscontinuousSMul G X] (f : K → G) (hf : Function.Injective f)
    (hsmul : ∀ (k : K) (x : X), f k • x = k • x) : ProperlyDiscontinuousSMul K X where
  finite_disjoint_inter_image hA hB := by
    have h := (finite_disjoint_inter_image (Γ := G) hA hB).preimage hf.injOn
    simpa only [Set.preimage_ofPred_eq, hsmul] using h

namespace Subgroup
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (S : Subgroup G)

/-- A subgroup whose actual left translations act properly discontinuously is
discrete in the topology inherited from the ambient topological group. -/
theorem discreteTopology_of_properlyDiscontinuousSMul [ProperlyDiscontinuousSMul S G] :
    DiscreteTopology S := by
  obtain ⟨U, hU, hfix⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self S (1 : G)
  have h1U : (1 : G) ∈ U := mem_of_mem_nhds hU
  have hpre : Subtype.val ⁻¹' U ∈ 𝓝 (1 : S) :=
    continuous_subtype_val.continuousAt hU
  have hsingleton : ({1} : Set S) ∈ 𝓝 (1 : S) := by
    apply mem_of_superset hpre
    intro s hs
    have h := hfix s ⟨(s : G), ⟨1, h1U, mul_one (s : G)⟩, hs⟩
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    change (s : G) = 1
    change (s : G) * 1 = 1 at h
    simpa only [mul_one] using h
  apply discreteTopology_of_isOpen_singleton_one
  exact isOpen_iff_mem_nhds.mpr fun x hx => by
    simpa only [Set.mem_singleton_iff.mp hx] using hsingleton

end Subgroup
