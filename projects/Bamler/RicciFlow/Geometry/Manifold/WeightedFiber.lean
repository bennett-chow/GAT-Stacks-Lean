/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.FiberInverseBranches
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Continuous and smooth sums of compactly supported weights over fibers

Local inverse branches near the closed support express the actual fiber sum
as a finite sum on a target neighborhood, preserving continuity or smoothness.
Neither global injectivity nor finiteness of the entire unweighted fiber is required.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff BigOperators

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  {n : WithTop ℕ∞} {w : M → ℝ} {f : M → N}

/-- A compactly supported smooth weight has a smooth sum over the actual
fibers of a continuous map which is a local diffeomorphism near its closed
support. The weight may have either sign, and the support may be empty. -/
theorem ContMDiff.finsum_fiber_of_isLocalDiffeomorphOn
    (hw : ContMDiff I 𝓘(ℝ) n w) (hwc : HasCompactSupport w)
    (hf : Continuous f) (hloc : IsLocalDiffeomorphOn I J n f (tsupport w)) :
    ContMDiff J 𝓘(ℝ) n (fun y => ∑ᶠ x : f ⁻¹' {y}, w x)  := by
  classical
  intro y
  obtain ⟨hK, hb, heq⟩ := hwc.eventuallyEq_finsum_fiber_inverseBranches hf hloc y
  let := hK.fintype
  have hsum : ContMDiffAt J 𝓘(ℝ) n
      (fun z => ∑ i : ↥(tsupport w ∩ f ⁻¹' {y}),
        w ((hloc ⟨i, i.property.1⟩).localInverse z)) y := by
    apply contMDiffAt_finsetSum
    intro i _
    let h := hloc ⟨i, i.property.1⟩
    exact (hw (h.localInverse y)).comp y (h.contMDiffOn_localInverse.contMDiffAt
      (h.localInverse.open_source.mem_nhds (hb i).1))
  exact hsum.congr_of_eventuallyEq heq

/-- A compactly supported continuous weight has a continuous sum over the actual
full fibers when the map is locally diffeomorphic on its closed support. -/
theorem Continuous.finsum_fiber_of_isLocalDiffeomorphOn
    (hw : Continuous w) (hwc : HasCompactSupport w)
    (hf : Continuous f) (hloc : IsLocalDiffeomorphOn I J n f (tsupport w)) :
    Continuous (fun y => ∑ᶠ x : f ⁻¹' {y}, w x) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨hK, hb, heq⟩ := hwc.eventuallyEq_finsum_fiber_inverseBranches hf hloc y
  let := hK.fintype
  have hsum : ContinuousAt
      (fun z => ∑ i : ↥(tsupport w ∩ f ⁻¹' {y}),
        w ((hloc ⟨i, i.property.1⟩).localInverse z)) y := by
    apply tendsto_finsetSum
    intro i _
    let h := hloc ⟨i, i.property.1⟩
    exact hw.continuousAt.comp
      (h.contMDiffOn_localInverse.continuousOn.continuousAt
        (h.localInverse.open_source.mem_nhds (hb i).1))
  exact hsum.congr_of_eventuallyEq heq
