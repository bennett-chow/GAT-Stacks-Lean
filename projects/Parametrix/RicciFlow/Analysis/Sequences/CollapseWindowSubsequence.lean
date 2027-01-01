/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sequences.InjectivityDichotomy
import RicciFlow.Analysis.Sequences.CollapsingScales

/-! # One finite collapsing subsequence with the prescribed time-window bound -/
set_option autoImplicit false
open Filter
open scoped Topology ENNReal
namespace RicciFlow.Analysis.Sequences

/-- A single strict subsequence has finite positive radii at most one, tends
to zero and satisfies the bound needed to retain the fixed [-1,0] limit slab.
Every real radius still represents the same original extended radius. -/
theorem finite_collapsing_subsequence_for_fixed_window
    (q : ℕ → ℝ≥0∞) (hq : ∀ i, 0 < q i) (hzero : Tendsto q atTop (𝓝 0))
    {α : ℝ} (hα : 0 < α) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ i, q (f i) ≠ ⊤ ∧ 0 < (q (f i)).toReal ∧ (q (f i)).toReal ≤ 1 ∧
        4 * (q (f i)).toReal ^ 2 ≤ α ∧ ENNReal.ofReal (q (f i)).toReal = q (f i)) ∧
      Tendsto (fun i => (q (f i)).toReal) atTop (𝓝 0) := by
  obtain ⟨f, hf, hfinite, hreal⟩ := finite_positive_subsequence_of_tendsto_zero q hq hzero
  have hsmall : ∀ᶠ i in atTop, 4 * (q (f i)).toReal ^ 2 < α :=
    (tendsto_curvature_coefficient_zero 4 hreal).eventually (gt_mem_nhds hα)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨fun i => f (i + N), hf.comp (strictMono_id.add_const N), ?_,
    hreal.comp (tendsto_add_atTop_nat N)⟩
  intro i
  obtain ⟨ht, hp, h1, heq⟩ := hfinite (i + N)
  exact ⟨ht, hp, h1, (hN (i + N) (Nat.le_add_left _ _)).le, heq⟩

end RicciFlow.Analysis.Sequences
