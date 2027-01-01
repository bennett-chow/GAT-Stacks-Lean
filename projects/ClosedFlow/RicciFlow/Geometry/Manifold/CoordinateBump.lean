/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Compactly supported functions that are coordinates near a point

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1: "`n` functions `ũ_1, …, ũ_n ∈ C^∞_c` that form a coordinate
system near a given point".

`exists_coordinate_bumps`: on a Hausdorff `C^∞` manifold modelled on `ℝⁿ`, every point `z` has
`n` smooth compactly supported functions `ũ_i` that agree with the coordinates of the extended
chart at `z` near `z`: `ũ_i ∘ (extChartAt z).symm = (·)_i` near `extChartAt z z`. They are a
smooth bump function at `z` times the chart coordinates.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace RicciFlow.Geometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **Coordinate functions with compact support.** Every point `z` has `n` smooth compactly
supported functions `ũ_i : M → ℝ` with `ũ_i ((extChartAt z).symm y) = y_i` for `y` near
`extChartAt z z`. -/
theorem exists_coordinate_bumps (z : M) :
    ∃ u : Fin n → M → ℝ, (∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u i)) ∧
      (∀ i, HasCompactSupport (u i)) ∧
      ∀ᶠ y in 𝓝 (extChartAt (𝓡 n) z z), ∀ i, u i ((extChartAt (𝓡 n) z).symm y) = y i := by
  obtain ⟨β⟩ : Nonempty (SmoothBumpFunction (𝓡 n) z) := inferInstance
  set e := extChartAt (𝓡 n) z with he
  refine ⟨fun i x => β x • (EuclideanSpace.proj i (e x)), fun i => ?_, fun i => ?_, ?_⟩
  · refine β.contMDiff_smul ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
  · exact β.hasCompactSupport.smul_right
  · have hone : ∀ᶠ y in 𝓝 (e z), β (e.symm y) = 1 := by
      have hc : ContinuousAt e.symm (e z) := continuousAt_extChartAt_symm z
      have h1 : ∀ᶠ x in 𝓝 z, β x = 1 := β.eventuallyEq_one
      have ht : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
        have := hc.tendsto
        rwa [he, extChartAt_to_inv] at this
      exact ht.eventually h1
    filter_upwards [hone, extChartAt_target_mem_nhds (I := 𝓡 n) z] with y hy hyt i
    simp [hy, e.right_inv hyt]

end RicciFlow.Geometry

end
