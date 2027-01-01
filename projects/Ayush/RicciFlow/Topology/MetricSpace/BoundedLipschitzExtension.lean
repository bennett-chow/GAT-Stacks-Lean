/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.RealExtension
import Mathlib.Topology.ContinuousMap.Bounded.Normed
/-! # Bounded real Lipschitz extensions along an isometry -/
open Set
open scoped NNReal BoundedContinuousFunction
namespace LipschitzWith
/-- A uniformly bounded real Lipschitz function extends along an isometry to a
bounded continuous function, preserving the Lipschitz constant and pointwise norm
bound. The source may be empty and the ambient may be only pseudometric. -/
theorem exists_bounded_extension_of_isometry
    {X Z : Type*} [MetricSpace X] [PseudoMetricSpace Z]
    {i : X → Z} (hi : Isometry i) {f : X → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ x, ‖f x‖ ≤ M) :
    ∃ g : Z →ᵇ ℝ, LipschitzWith L g ∧ (∀ x, g (i x) = f x) ∧ ∀ z, ‖g z‖ ≤ M := by
  obtain ⟨g, hg, he⟩ := hf.exists_extension_along_isometry i hi
  let g' : Z → ℝ := fun z => min M (max (-M) (g z))
  have hg' : LipschitzWith L g' := (hg.const_max (-M)).const_min M
  have hb' (z : Z) : ‖g' z‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (neg_le_self hM) (le_max_left _ _), min_le_left _ _⟩
  let G : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g' hg'.continuous M hb'
  refine ⟨G, hg', ?_, hb'⟩
  intro x
  change min M (max (-M) (g (i x))) = f x
  rw [he x, max_eq_right (abs_le.mp (hb x)).1, min_eq_right (abs_le.mp (hb x)).2]
end LipschitzWith
