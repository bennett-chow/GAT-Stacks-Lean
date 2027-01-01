/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Instances.Real.Lemmas
/-! # Strict left limits at the greatest time
The subtype carries its inherited topology; no order-topology instance is imposed.
-/
open Set Filter
open scoped Topology
namespace Filter
/-- On a real time set with a greatest element, adjoining that element does not
alter convergence to the function's value there. -/
theorem tendsto_comap_nhds_iff_nhdsLT_of_greatest
    {S : Set ℝ} (t₀ : S) (hS : ∀ t : S, t ≤ t₀)
    {X : Type*} [TopologicalSpace X] (f : S → X) :
    Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝 (t₀ : ℝ))) (𝓝 (f t₀)) ↔
    Tendsto f (comap (fun t : S => (t : ℝ)) (𝓝[<] (t₀ : ℝ))) (𝓝 (f t₀)) := by
  have hpre : (fun t : S => (t : ℝ)) ⁻¹' Iic (t₀ : ℝ) = univ :=
    eq_univ_of_forall fun t => hS t
  have hLE : comap (fun t : S => (t : ℝ)) (𝓝[≤] (t₀ : ℝ)) =
      comap (fun t : S => (t : ℝ)) (𝓝 (t₀ : ℝ)) := by
    rw [nhdsWithin, comap_inf, comap_principal, hpre, principal_univ, inf_top_eq]
  have hpure : comap (fun t : S => (t : ℝ)) (pure (t₀ : ℝ)) = pure t₀ := by
    rw [comap_pure, ← principal_singleton]
    congr 1
    ext t
    simp only [mem_preimage, mem_singleton_iff]
    exact Subtype.ext_iff.symm
  rw [← hLE, ← Iio_insert, nhdsWithin_insert, comap_sup, hpure, tendsto_sup]
  have hp : Tendsto f (pure t₀) (𝓝 (f t₀)) := by
    rw [Tendsto, map_pure]
    exact pure_le_nhds _
  exact and_iff_right hp
end Filter
