/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.InnerProductSpace.WeakCompactness
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-! Weak subsequences in arbitrary real Hilbert spaces via the sequence's closed span. -/
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.Analysis.InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A bounded sequence in a real Hilbert space has a weakly convergent
subsequence, without a separability assumption on the ambient space. -/
theorem exists_weak_subsequence_of_norm_bounded
    {C : ℝ} (u : ℕ → V) (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (v : V), StrictMono σ ∧ ‖v‖ ≤ C ∧
      ∀ z, Tendsto (fun n => inner ℝ (u (σ n)) z) atTop (𝓝 (inner ℝ v z)) := by
  let S := (Submodule.span ℝ (range u)).topologicalClosure
  let : CompleteSpace S :=
    (Submodule.span ℝ (range u)).isClosed_topologicalClosure.completeSpace_coe
  have hsep : IsSeparable (S : Set V) := (countable_range u).isSeparable.span.closure
  let : SeparableSpace S := hsep.separableSpace
  let U : ℕ → S := fun n => ⟨u n,
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))⟩
  obtain ⟨σ, v, hσ, hv⟩ := exists_weakly_convergent_subsequence_of_norm_bounded
    U (fun n => hu n)
  have hweak (z : V) : Tendsto (fun n => inner ℝ (u (σ n)) z) atTop
      (𝓝 (inner ℝ (v : V) z)) := by
    simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
      hv (S.orthogonalProjectionOnto z)
  have hnorm : ‖(v : V)‖ ≤ C := by
    have hh : inner ℝ (v : V) (v : V) ≤ C * ‖(v : V)‖ := le_of_tendsto (hweak v)
      (Eventually.of_forall fun n => (real_inner_le_norm (u (σ n)) v).trans
        (mul_le_mul_of_nonneg_right (hu (σ n)) (norm_nonneg (v : V))))
    rw [real_inner_self_eq_norm_sq] at hh
    have hC : 0 ≤ C := (norm_nonneg (u 0)).trans (hu 0)
    nlinarith [norm_nonneg (v : V)]
  exact ⟨σ, v, hσ, hnorm, hweak⟩
end DifferentialGeometry.Analysis.InnerProductSpace
