/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Subtracting bundle-valued maps over a common base map

The parameter space need not be the bundle's base. In particular it may include
time as well as a spatial point.
-/

open Bundle Set Filter
open scoped Manifold Topology ContDiff Bundle

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EP HP P EB HB B F : Type*}
  [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [TopologicalSpace HP]
  {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} {b : P → B} {u v : ∀ p, V (b p)} {s : Set P} {p : P}

/-- Difference of smooth bundle-valued maps lying over the same base map. -/
theorem ContMDiffWithinAt.sub_bundle
    (hu : ContMDiffWithinAt IP (IB.prod 𝓘(𝕜, F)) n
      (fun q => TotalSpace.mk' F (b q) (u q)) s p)
    (hv : ContMDiffWithinAt IP (IB.prod 𝓘(𝕜, F)) n
      (fun q => TotalSpace.mk' F (b q) (v q)) s p) :
    ContMDiffWithinAt IP (IB.prod 𝓘(𝕜, F)) n
      (fun q => TotalSpace.mk' F (b q) (u q - v q)) s p := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hu hv ⊢
  refine ⟨hu.1, ?_⟩
  let e := trivializationAt F V (b p)
  have hn : b ⁻¹' e.baseSet ∈ 𝓝[s] p :=
    hu.1.continuousWithinAt (e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt F V (b p)))
  refine (hu.2.sub hv.2).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hn] with q hq
    exact (e.linear 𝕜 hq).map_sub (u q) (v q)
  · exact (e.linear 𝕜 (FiberBundle.mem_baseSet_trivializationAt F V (b p))).map_sub
      (u p) (v p)

/-- Setwise version of subtraction over a common base map. -/
theorem ContMDiffOn.sub_bundle
    (hu : ContMDiffOn IP (IB.prod 𝓘(𝕜, F)) n
      (fun q => TotalSpace.mk' F (b q) (u q)) s)
    (hv : ContMDiffOn IP (IB.prod 𝓘(𝕜, F)) n
      (fun q => TotalSpace.mk' F (b q) (v q)) s) :
    ContMDiffOn IP (IB.prod 𝓘(𝕜, F)) n
      (fun q => TotalSpace.mk' F (b q) (u q - v q)) s :=
  fun p hp => (hu p hp).sub_bundle (hv p hp)
