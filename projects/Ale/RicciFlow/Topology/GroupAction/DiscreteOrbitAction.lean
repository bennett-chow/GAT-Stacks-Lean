/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Algebra.ConstMulAction

/-! # Proper free actions with a continuous orbit map are discrete

No topological-group structure on the acting group is needed. A continuous
orbit map pulls the isolating neighborhoods of a proper free orbit back to
singleton neighborhoods in the actual given topology on the acting group.
-/

open Set Filter Topology
namespace ProperlyDiscontinuousSMul
variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [T2Space X] [LocallyCompactSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [ProperlyDiscontinuousSMul G X] [IsCancelSMul G X]

/-- A proper free action with one continuous orbit map has a discrete acting
group in its actual topology, without assuming that topology is a group topology. -/
theorem discreteTopology_of_continuous_orbitMap (x : X)
    (horbit : Continuous (fun a : G => a • x)) : DiscreteTopology G := by
  apply discreteTopology_iff_singleton_mem_nhds.mpr
  intro a
  obtain ⟨U, hU, hfix⟩ := exists_nhds_image_smul_eq_self G x
  have hx : x ∈ U := mem_of_mem_nhds hU
  have hpre : (fun b : G => a⁻¹ • (b • x)) ⁻¹' U ∈ 𝓝 a :=
    ((continuous_const_smul a⁻¹).comp horbit).continuousAt
      (by simpa only [Function.comp_apply, inv_smul_smul] using hU)
  apply mem_of_superset hpre
  intro b hb
  change a⁻¹ • (b • x) ∈ U at hb
  apply Set.mem_singleton_iff.mpr
  have hbx := hfix (a⁻¹ * b)
    ⟨(a⁻¹ * b) • x, ⟨x, hx, rfl⟩, by simpa only [mul_smul] using hb⟩
  apply IsCancelSMul.right_cancel b a x
  simpa only [mul_smul, smul_inv_smul] using congrArg (fun y => a • y) hbx

end ProperlyDiscontinuousSMul
