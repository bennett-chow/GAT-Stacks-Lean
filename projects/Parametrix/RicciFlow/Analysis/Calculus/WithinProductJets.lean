/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! # Actual within-jets on product domains with closed parameter faces -/

noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {P E F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual derivatives within a right product factor remain jointly smooth on
the same product, even when that factor has a boundary. -/
theorem contDiffOn_fderivWithin_right_slice
    {S : Set P} {T : Set E} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : P × E → F} (hf : ContDiffOn ℝ ∞ f (S ×ˢ T)) :
    ContDiffOn ℝ ∞ (fun q : P × E => fderivWithin ℝ (fun y => f (q.1, y)) T q.2)
      (S ×ˢ T) := by
  let L := (ContinuousLinearMap.compL ℝ E (P × E) F).flip
    (ContinuousLinearMap.inr ℝ P E)
  have hh := L.contDiff.comp_contDiffOn (hf.fderivWithin (m := ∞) (hS.prod hT) (by simp))
  apply hh.congr
  intro q hq
  have hd := (hf.differentiableOn (by simp) q hq).hasFDerivWithinAt
  have hp : HasFDerivWithinAt (fun y : E => (q.1, y))
      (ContinuousLinearMap.inr ℝ P E) T q.2 :=
    ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).hasFDerivWithinAt
  have hmap : MapsTo (fun y : E => (q.1, y)) T (S ×ˢ T) := fun y hy => ⟨hq.1, hy⟩
  exact (hd.comp q.2 hp hmap).fderivWithin (hT q.2 hq.2)

/-- Every finite actual within-jet in a product factor is jointly smooth on the
whole product. No extension of either factor and no ordinary boundary derivative
is used. -/
theorem contDiffOn_iteratedFDerivWithin_right_slice
    {S : Set P} {T : Set E} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : P × E → F} (hf : ContDiffOn ℝ ∞ f (S ×ˢ T)) (k : ℕ) :
    ContDiffOn ℝ ∞
      (fun q : P × E => iteratedFDerivWithin ℝ k (fun y => f (q.1, y)) T q.2)
      (S ×ˢ T) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp_contDiffOn hf
  | succ k ih =>
    have hh := contDiffOn_fderivWithin_right_slice hS hT ih
    have hc := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => E) F).symm.contDiff.comp_contDiffOn hh
    exact hc
end RicciFlow.Analysis.Calculus
