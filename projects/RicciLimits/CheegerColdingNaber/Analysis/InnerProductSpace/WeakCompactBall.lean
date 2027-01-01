/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace

/-! Weak compactness of balls in real Hilbert spaces, without separability. -/
noncomputable section
open Set Metric
open scoped Topology RealInnerProductSpace
namespace InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Closed Hilbert balls are compact for the canonical weak topology. -/
theorem isCompact_toWeakSpace_closedBall (x : E) (r : ℝ) :
    IsCompact (toWeakSpace ℝ E '' closedBall x r) := by
  let T : WeakDual ℝ E → WeakSpace ℝ E := fun w =>
    toWeakSpace ℝ E ((toDual ℝ E).symm (WeakDual.toStrongDual w))
  have hT : Continuous T := by
    apply WeakBilin.continuous_of_continuous_eval
    intro F
    have heq (w : WeakDual ℝ E) :
        F ((toDual ℝ E).symm (WeakDual.toStrongDual w)) = w ((toDual ℝ E).symm F) := by
      rw [← toDual_symm_apply, real_inner_comm, toDual_symm_apply]
      rfl
    change Continuous (fun w => F ((toDual ℝ E).symm (WeakDual.toStrongDual w)))
    simpa only [heq] using WeakDual.eval_continuous ((toDual ℝ E).symm F)
  have h := (WeakDual.isCompact_closedBall ((toDual ℝ E) x) r).image hT
  convert h using 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨StrongDual.toWeakDual ((toDual ℝ E) z), ?_, ?_⟩
    · change dist ((toDual ℝ E) z) ((toDual ℝ E) x) ≤ r
      simpa only [(toDual ℝ E).isometry.dist_eq, mem_closedBall] using hz
    · simp only [T, WeakDual.toStrongDual, LinearEquiv.symm_apply_apply,
        LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(toDual ℝ E).symm (WeakDual.toStrongDual w), ?_, rfl⟩
    change dist ((toDual ℝ E).symm (WeakDual.toStrongDual w)) x ≤ r
    rw [← (toDual ℝ E).isometry.dist_eq, LinearIsometryEquiv.apply_symm_apply]
    exact hw
end InnerProductSpace
