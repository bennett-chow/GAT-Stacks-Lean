/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Isometry
/-! # Real Lipschitz extensions along isometries -/
open scoped NNReal
namespace LipschitzWith
/-- A real Lipschitz function extends along any isometry, with the same constant.
Neither completeness nor a point in the source is required. -/
theorem exists_extension_along_isometry
    {X Z : Type*} [MetricSpace X] [PseudoMetricSpace Z]
    {L : ℝ≥0} {φ : X → ℝ} (hφ : LipschitzWith L φ)
    (i : X → Z) (hi : Isometry i) :
    ∃ ψ : Z → ℝ, LipschitzWith L ψ ∧ ∀ x, ψ (i x) = φ x := by
  let φ' := Function.extend i φ (fun _ => 0)
  have hφ' (x : X) : φ' (i x) = φ x := hi.injective.extend_apply φ (fun _ => 0) x
  have hset : LipschitzOnWith L φ' (Set.range i) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hφ', hφ', hi.edist_eq]
    exact hφ x y
  obtain ⟨ψ, hψ, he⟩ := hset.extend_real
  exact ⟨ψ, hψ, fun x => (he ⟨x, rfl⟩).symm.trans (hφ' x)⟩
end LipschitzWith
