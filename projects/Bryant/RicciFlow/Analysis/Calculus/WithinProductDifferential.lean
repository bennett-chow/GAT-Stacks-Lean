/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinProductJets
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Partial differentials on products with closed faces -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E P F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The left partial is the actual within differential restricted to the left factor. -/
theorem fderivWithin_left_slice
    {S : Set E} {T : Set P} (hS : UniqueDiffOn ℝ S)
    {f : E × P → F} {p : E × P} (hp : p ∈ S ×ˢ T)
    (hf : DifferentiableWithinAt ℝ f (S ×ˢ T) p) :
    fderivWithin ℝ (fun x => f (x, p.2)) S p.1 =
      (fderivWithin ℝ f (S ×ˢ T) p).comp (ContinuousLinearMap.inl ℝ E P) := by
  have hi := ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk
    (hasFDerivAt_const p.2 p.1)).hasFDerivWithinAt (s := S)
  exact (hf.hasFDerivWithinAt.comp (s := S) (t := S ×ˢ T) p.1 hi
    (fun x hx => ⟨hx, hp.2⟩)).fderivWithin
    (hS p.1 hp.1)

/-- The right partial is the actual within differential restricted to the right factor. -/
theorem fderivWithin_right_slice
    {S : Set E} {T : Set P} (hT : UniqueDiffOn ℝ T)
    {f : E × P → F} {p : E × P} (hp : p ∈ S ×ˢ T)
    (hf : DifferentiableWithinAt ℝ f (S ×ˢ T) p) :
    fderivWithin ℝ (fun y => f (p.1, y)) T p.2 =
      (fderivWithin ℝ f (S ×ˢ T) p).comp (ContinuousLinearMap.inr ℝ E P) := by
  have hi := ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk
    (hasFDerivAt_id p.2)).hasFDerivWithinAt (s := T)
  exact (hf.hasFDerivWithinAt.comp (s := T) (t := S ×ˢ T) p.2 hi
    (fun y hy => ⟨hp.1, hy⟩)).fderivWithin
    (hT p.2 hp.2)

/-- The actual within differential splits into its two within partials. -/
theorem fderivWithin_product_eq_partials
    {S : Set E} {T : Set P} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : E × P → F} {p : E × P} (hp : p ∈ S ×ˢ T)
    (hf : DifferentiableWithinAt ℝ f (S ×ˢ T) p) :
    fderivWithin ℝ f (S ×ˢ T) p =
      (fderivWithin ℝ (fun x => f (x, p.2)) S p.1).comp
        (ContinuousLinearMap.fst ℝ E P) +
      (fderivWithin ℝ (fun y => f (p.1, y)) T p.2).comp
        (ContinuousLinearMap.snd ℝ E P) := by
  rw [fderivWithin_left_slice hS hp hf, fderivWithin_right_slice hT hp hf]
  apply ContinuousLinearMap.ext
  intro v
  change fderivWithin ℝ f (S ×ˢ T) p v =
    fderivWithin ℝ f (S ×ˢ T) p (v.1, 0) +
      fderivWithin ℝ f (S ×ˢ T) p (0, v.2)
  rw [← map_add]
  simp only [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta]

/-- Left partial differentiation preserves joint smoothness on the original product. -/
theorem contDiffOn_fderivWithin_left_slice
    {S : Set E} {T : Set P} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : E × P → F} (hf : ContDiffOn ℝ ∞ f (S ×ˢ T)) :
    ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ (fun x => f (x, p.2)) S p.1)
      (S ×ˢ T) := by
  let L := (ContinuousLinearMap.compL ℝ E (E × P) F).flip
    (ContinuousLinearMap.inl ℝ E P)
  have hh := L.contDiff.comp_contDiffOn (hf.fderivWithin (m := ∞) (hS.prod hT) (by simp))
  exact hh.congr fun p hp => fderivWithin_left_slice hS hp
    (hf.differentiableOn (by simp) p hp)

/-- Every left within-jet is jointly smooth, including both factors' boundary faces. -/
theorem contDiffOn_iteratedFDerivWithin_left_slice
    {S : Set E} {T : Set P} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : E × P → F} (hf : ContDiffOn ℝ ∞ f (S ×ˢ T)) (k : ℕ) :
    ContDiffOn ℝ ∞
      (fun p => iteratedFDerivWithin ℝ k (fun x => f (x, p.2)) S p.1)
      (S ×ˢ T) := by
  induction k with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp_contDiffOn hf
  | succ k ih =>
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => E) F).symm.contDiff.comp_contDiffOn
        (contDiffOn_fderivWithin_left_slice hS hT ih)

end RicciFlow.Analysis.Calculus
