/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.HilbertWeakSequence
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Closed Hilbert graph limits under scalar convergence and bounded energy. -/
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.Analysis.InnerProductSpace
variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- A bounded graph limit preserves an actual closed linear inequality. -/
theorem exists_preimage_of_bounded_graph_limit_le
    (A : V →L[ℝ] W) (l : V →L[ℝ] ℝ) (u : ℕ → V) {v : W} {C c : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ C) (hv : Tendsto (fun n => A (u n)) atTop (𝓝 v))
    (hl : ∀ n, l (u n) ≤ c) :
    ∃ w : V, A w = v ∧ ‖w‖ ≤ C ∧ l w ≤ c := by
  obtain ⟨σ, w, hσ, hw, hweak⟩ := exists_weak_subsequence_of_norm_bounded u hu
  have hAw : A w = v := by
    apply ext_inner_right ℝ
    intro z
    have hl : Tendsto (fun n => inner ℝ (A (u (σ n))) z) atTop (𝓝 (inner ℝ (A w) z)) := by
      simpa only [ContinuousLinearMap.adjoint_inner_right] using hweak (A.adjoint z)
    have hr : Tendsto (fun n => inner ℝ (A (u (σ n))) z) atTop (𝓝 (inner ℝ v z)) :=
      (hv.comp hσ.tendsto_atTop).inner tendsto_const_nhds
    exact tendsto_nhds_unique hl hr
  have hlw : Tendsto (fun n => l (u (σ n))) atTop (𝓝 (l w)) := by
    simpa only [ContinuousLinearMap.adjoint_inner_right, RCLike.inner_apply,
      conj_trivial, one_mul] using hweak (l.adjoint 1)
  exact ⟨w, hAw, hw, le_of_tendsto hlw (Eventually.of_forall fun n => hl (σ n))⟩
end DifferentialGeometry.Analysis.InnerProductSpace
