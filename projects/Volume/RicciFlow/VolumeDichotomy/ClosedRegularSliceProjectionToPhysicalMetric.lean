/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.SliceManifoldBridge
import RicciFlow.Bamler.MetricFlow.SliceMetricDistance

/-! # The whole native regular time slice maps continuously to the metric-flow slice -/
noncomputable section
open Set RicciFlow.Geometry Bamler Bamler.MetricFlow
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Projection of the regular spacetime slice to the physical metric slice is continuous
at every regular point, allowing different local dimensions in the same time slice. -/
theorem exists_continuous_regular_slice_projection {I : Set ℝ} {F : MetricFlow I}
    (ord : I.OrdConnected) (nontriv : I.Nontrivial)
    (compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    (t : I) :
    let M := F.regularPartSpacetime ord nontriv compat
    ∃ f : M.slice t → F.Slice t, Continuous f ∧
      ∀ x, (⟨t, f x⟩ : F.SpaceTime) = x.val.val := by
  intro M
  let f (x : M.slice t) : F.Slice t := cast (congrArg F.Slice
    (Subtype.ext x.property : x.val.val.time = t)) x.val.val.point
  have lifted (x : M.slice t) : ∃ n, ∃ z : SliceManifold F t n,
      SliceManifold.toSpacetimeSlice ord nontriv compat z = x := by
    obtain ⟨n,w,eq⟩ := SliceManifold.exists_val_eq x.val
    obtain ⟨φ, dim, p, hp⟩ := w.property.2
    exact ⟨n, ⟨x.val, x.property, φ, dim, p, hp.trans eq⟩, Subtype.ext rfl⟩
  refine ⟨f,continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro x
    obtain ⟨n,z,rfl⟩ := lifted x
    apply (SliceManifold.isOpenEmbedding_toSpacetimeSlice ord nontriv compat).continuousAt_iff.mp
    exact (SliceManifold.continuous_toSlice (F := F) (n := n) t.property).continuousAt
  · intro x
    obtain ⟨n,z,rfl⟩ := lifted x
    exact SliceManifold.mk_toSlice t.property z

end RicciFlow.VolumeDichotomy
