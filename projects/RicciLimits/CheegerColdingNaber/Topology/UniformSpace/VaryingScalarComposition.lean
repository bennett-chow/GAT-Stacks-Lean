/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-! Continuous compositions of uniformly close varying bounded scalar maps. -/
open Set Filter
open scoped Topology
namespace Filter

/-- Uniformly close scalar maps on varying domains remain uniformly close
after continuous composition when one family has uniformly bounded range. -/
theorem eventually_uniformly_close_comp_of_bounded
    {ι : Type*} {l : Filter ι} {X : ι → Type*} (u v : ∀ i, X i → ℝ) {C : ℝ}
    (hv : ∀ i x, |v i x| ≤ C)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, |u i x - v i x| < ε)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, |ψ (u i x) - ψ (v i x)| < ε := by
  let B := |C| + 1
  have huc : UniformContinuousOn ψ (Icc (-B) B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hψ.continuousOn
  intro ε hε
  obtain ⟨δ, hδ, hδclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [hclose (min 1 δ) (lt_min zero_lt_one hδ)] with i hi
  intro x
  have hvC := (hv i x).trans (le_abs_self C)
  have hvB : v i x ∈ Icc (-B) B := by
    have hh := abs_le.mp hvC
    constructor <;> dsimp only [B] <;> linarith
  have huB : u i x ∈ Icc (-B) B := by
    have hh := abs_le.mp hvC
    have hd := abs_lt.mp ((hi x).trans_le (min_le_left 1 δ))
    constructor <;> dsimp only [B] <;> linarith
  have hd : dist (u i x) (v i x) < δ := by
    rw [Real.dist_eq]
    exact (hi x).trans_le (min_le_right 1 δ)
  simpa only [Real.dist_eq] using hδclose (u i x) huB (v i x) hvB hd
end Filter
