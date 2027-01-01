/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Iterating a differential expressed as a sum of fixed linear images -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {Z F G H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A differential assembled from fixed linear images of two smooth fields
has higher derivatives assembled from the same fields' higher derivatives. -/
theorem iteratedFDerivWithin_succ_of_linear_decomposition
    {S : Set Z} (hS : UniqueDiffOn ℝ S) (f : Z → F) (a : Z → G) (b : Z → H)
    (T : G →L[ℝ] (Z →L[ℝ] F)) (X : H →L[ℝ] (Z →L[ℝ] F))
    (m : ℕ) {z : Z} (hz : z ∈ S)
    (ha : ContDiffWithinAt ℝ m a S z) (hb : ContDiffWithinAt ℝ m b S z)
    (hd : EqOn (fderivWithin ℝ f S) (fun p => T (a p) + X (b p)) S) :
    iteratedFDerivWithin ℝ (m + 1) f S z =
      (continuousMultilinearCurryRightEquiv' ℝ m Z F).symm
        (T.compContinuousMultilinearMap (iteratedFDerivWithin ℝ m a S z) +
          X.compContinuousMultilinearMap (iteratedFDerivWithin ℝ m b S z)) := by
  rw [iteratedFDerivWithin_succ_eq_comp_right hS hz]
  change (continuousMultilinearCurryRightEquiv' ℝ m Z F).symm _ = _
  apply congrArg (continuousMultilinearCurryRightEquiv' ℝ m Z F).symm
  rw [iteratedFDerivWithin_congr hd hz m]
  have hT : ContDiffWithinAt ℝ m (fun p => T (a p)) S z :=
    T.contDiff.comp_contDiffWithinAt ha
  have hX : ContDiffWithinAt ℝ m (fun p => X (b p)) S z :=
    X.contDiff.comp_contDiffWithinAt hb
  rw [fun_iteratedFDerivWithin_add_apply hT hX hS hz]
  change iteratedFDerivWithin ℝ m (T ∘ a) S z + iteratedFDerivWithin ℝ m (X ∘ b) S z = _
  rw [T.iteratedFDerivWithin_comp_left ha hS hz le_rfl,
    X.iteratedFDerivWithin_comp_left hb hS hz le_rfl]

end RicciFlow.Analysis.Calculus
