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
variable {V W Z : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Strong scalar convergence and uniform Hilbert bounds retain an actual
preimage and the limiting energy estimate, without ambient separability. -/
theorem exists_preimage_of_bounded_graph_limit
    (A : V →L[ℝ] W) (B : V →L[ℝ] Z) (u : ℕ → V) {v : W} {C D : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ C) (hv : Tendsto (fun n => A (u n)) atTop (𝓝 v))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 D)) (hB : ∀ n, ‖B (u n)‖ ≤ a n) :
    ∃ w : V, A w = v ∧ ‖w‖ ≤ C ∧ ‖B w‖ ≤ D := by
  obtain ⟨σ, w, hσ, hw, hweak⟩ := exists_weak_subsequence_of_norm_bounded u hu
  have hAw : A w = v := by
    apply ext_inner_right ℝ
    intro z
    have hl : Tendsto (fun n => inner ℝ (A (u (σ n))) z) atTop (𝓝 (inner ℝ (A w) z)) := by
      simpa only [ContinuousLinearMap.adjoint_inner_right] using hweak (A.adjoint z)
    have hr : Tendsto (fun n => inner ℝ (A (u (σ n))) z) atTop (𝓝 (inner ℝ v z)) :=
      (hv.comp hσ.tendsto_atTop).inner tendsto_const_nhds
    exact tendsto_nhds_unique hl hr
  have hBw : ‖B w‖ ≤ D := by
    have hl : Tendsto (fun n => inner ℝ (B (u (σ n))) (B w)) atTop
        (𝓝 (inner ℝ (B w) (B w))) := by
      simpa only [ContinuousLinearMap.adjoint_inner_right] using hweak (B.adjoint (B w))
    have hr := (ha.comp hσ.tendsto_atTop).mul_const ‖B w‖
    have hh := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun n =>
      (real_inner_le_norm (B (u (σ n))) (B w)).trans
        (mul_le_mul_of_nonneg_right (hB (σ n)) (norm_nonneg (B w))))
    rw [real_inner_self_eq_norm_sq] at hh
    have hD : 0 ≤ D := ge_of_tendsto ha
      (Eventually.of_forall fun n => (norm_nonneg (B (u n))).trans (hB n))
    nlinarith [norm_nonneg (B w)]
  exact ⟨w, hAw, hw, hBw⟩
end DifferentialGeometry.Analysis.InnerProductSpace
