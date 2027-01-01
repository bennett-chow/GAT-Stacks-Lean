/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! # Hausdorff total spaces of actual fiber bundles

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `totalSpace_t2Space` from `instT2SpaceTotalSpace` in
`Topology/FiberBundle/Separation.lean`. Changes: stated as a theorem in place of an instance;
variables renamed; minor tactic edits.
-/

set_option autoImplicit false
open Bundle Filter
open scoped Topology
namespace FiberBundle
variable {B F : Type*} {E : B → Type*}
  [TopologicalSpace B] [TopologicalSpace F] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [T2Space B] [T2Space F]

/-- A bundle over a Hausdorff base with Hausdorff model fiber has Hausdorff
total space. Points over one base point are separated in one genuine common
trivialization; points over different base points are separated by projection. -/
theorem totalSpace_t2Space : T2Space (TotalSpace F E) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_cases hp : x.proj = y.proj
  · let e := trivializationAt F E x.proj
    have hx : x ∈ e.source := mem_trivializationAt_proj_source
    have hy : y ∈ e.source := by
      rw [Trivialization.mem_source, ← hp]
      exact mem_baseSet_trivializationAt F E x.proj
    have he : e x ≠ e y := fun h => hxy (e.injOn hx hy h)
    exact (e.continuousAt hx).tendsto.disjoint (disjoint_nhds_nhds.mpr he)
      (e.continuousAt hy).tendsto
  · exact (continuous_proj F E).continuousAt.tendsto.disjoint
      (disjoint_nhds_nhds.mpr hp) (continuous_proj F E).continuousAt.tendsto

end FiberBundle
