/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! # Equicontinuity input for actual full within-jets -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff NNReal
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One higher actual within-jet bound gives a Lipschitz bound on a convex
observation set, while the derivative domain remains fixed. -/
theorem lipschitzOnWith_iteratedFDerivWithin
    {S Q : Set E} (hS : UniqueDiffOn ℝ S) (hQ : Convex ℝ Q) (hQS : Q ⊆ S)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f S) (k : ℕ) (C : ℝ≥0)
    (hbound : ∀ x ∈ Q, ‖iteratedFDerivWithin ℝ (k + 1) f S x‖ ≤ C) :
    LipschitzOnWith C (iteratedFDerivWithin ℝ k f S) Q := by
  apply hQ.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := fun x => (iteratedFDerivWithin ℝ (k + 1) f S x).curryLeft)
  · intro x hx
    exact ((hf.ftaylorSeriesWithin hS).fderivWithin k
      (by exact_mod_cast (show (k : ℕ∞) < ⊤ by simp)) x (hQS hx)).mono hQS
  · intro x hx
    exact_mod_cast (show ‖(iteratedFDerivWithin ℝ (k + 1) f S x).curryLeft‖ ≤ C by
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact hbound x hx)

end RicciFlow.Analysis.Calculus
