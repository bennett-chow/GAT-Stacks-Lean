/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.MetricSpace.Pseudo.Defs
/-! # One-sided continuity on a subset of the real line
For a function on a real subset `S`, continuity at `t₀` within the times not after (not before)
`t₀` is convergence along the times of `S` approaching `t₀` strictly from the left (right).
-/
open Set Filter
open scoped Topology
namespace Filter

/-- On a real time subset, continuity within the closed left side is convergence from the
strict left side. -/
theorem continuousWithinAt_Iic_iff_tendsto_left {S : Set ℝ} {X : Type*} [TopologicalSpace X]
    (f : S → X) (t₀ : S) :
    ContinuousWithinAt f {t | (t : ℝ) ≤ t₀} t₀ ↔
      Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ))) (𝓝 (f t₀)) := by
  have hpure : comap (fun t : S => (t : ℝ)) (pure (t₀ : ℝ)) = pure t₀ := by
    rw [comap_pure, ← principal_singleton]
    congr 1
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    exact Subtype.ext_iff.symm
  have hset : {t : S | (t : ℝ) ≤ t₀} = (fun t : S => (t : ℝ)) ⁻¹' Iic (t₀ : ℝ) := rfl
  have hp : Tendsto f (pure t₀) (𝓝 (f t₀)) := by
    rw [Tendsto, map_pure]
    exact pure_le_nhds _
  rw [ContinuousWithinAt, nhdsWithin, nhds_subtype, hset, ← comap_principal, ← comap_inf,
    ← nhdsWithin, ← Iio_insert, nhdsWithin_insert, comap_sup, hpure, tendsto_sup]
  simp only [hp, true_and]

/-- On a real time subset, continuity within the closed right side is convergence from the
strict right side. -/
theorem continuousWithinAt_Ici_iff_tendsto_right {S : Set ℝ} {X : Type*}
    [TopologicalSpace X] (f : S → X) (t₀ : S) :
    ContinuousWithinAt f {t | (t₀ : ℝ) ≤ t} t₀ ↔
      Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[>] (t₀ : ℝ))) (𝓝 (f t₀)) := by
  have hpure : comap (fun t : S => (t : ℝ)) (pure (t₀ : ℝ)) = pure t₀ := by
    rw [comap_pure, ← principal_singleton]
    congr 1
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    exact Subtype.ext_iff.symm
  have hset : {t : S | (t₀ : ℝ) ≤ t} = (fun t : S => (t : ℝ)) ⁻¹' Ici (t₀ : ℝ) := rfl
  have hp : Tendsto f (pure t₀) (𝓝 (f t₀)) := by
    rw [Tendsto, map_pure]
    exact pure_le_nhds _
  rw [ContinuousWithinAt, nhdsWithin, nhds_subtype, hset, ← comap_principal, ← comap_inf,
    ← nhdsWithin, ← Ioi_insert, nhdsWithin_insert, comap_sup, hpure, tendsto_sup]
  simp only [hp, true_and]

end Filter
