/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinProductCommutation

/-! # The differential of mixed within-jets on products -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E P F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Mixed actual within-jets are jointly smooth on the original product. -/
theorem contDiffOn_product_mixed_within_jet
    {S : Set E} {T : Set P} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : E × P → F} (hf : ContDiffOn ℝ ∞ f (S ×ˢ T)) (m n : ℕ) :
    ContDiffOn ℝ ∞ (fun p => iteratedFDerivWithin ℝ m
      (fun x => iteratedFDerivWithin ℝ n (fun y => f (x, y)) T p.2) S p.1)
      (S ×ˢ T) :=
  contDiffOn_iteratedFDerivWithin_left_slice hS hT
    (contDiffOn_iteratedFDerivWithin_right_slice hS hT hf n) m

/-- The full differential of a mixed within-jet is assembled from the next
left jet and the next right jet by fixed continuous linear maps. -/
theorem fderivWithin_product_mixed_jet
    {S : Set E} {T : Set P} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (haccS : S ⊆ closure (interior S)) (haccT : T ⊆ closure (interior T))
    {f : E × P → F} (hf : ContDiffOn ℝ ∞ f (S ×ˢ T))
    (m n : ℕ) {p : E × P} (hp : p ∈ S ×ˢ T) :
    fderivWithin ℝ (fun q => iteratedFDerivWithin ℝ m
      (fun x => iteratedFDerivWithin ℝ n (fun y => f (x, y)) T q.2) S q.1)
      (S ×ˢ T) p =
      (iteratedFDerivWithin ℝ (m + 1)
        (fun x => iteratedFDerivWithin ℝ n (fun y => f (x, y)) T p.2) S p.1).curryLeft.comp
          (ContinuousLinearMap.fst ℝ E P) +
      (ContinuousLinearMap.compContinuousMultilinearMap
        (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (n + 1) => P) F).toContinuousLinearEquiv.toContinuousLinearMap
        (iteratedFDerivWithin ℝ m
          (fun x => iteratedFDerivWithin ℝ (n + 1) (fun y => f (x, y)) T p.2)
          S p.1)).flipLinear.comp
          (ContinuousLinearMap.snd ℝ E P) := by
  let H (q : E × P) := iteratedFDerivWithin ℝ n (fun y => f (q.1, y)) T q.2
  have hH : ContDiffOn ℝ ∞ H (S ×ˢ T) :=
    contDiffOn_iteratedFDerivWithin_right_slice hS hT hf n
  have hm := contDiffOn_iteratedFDerivWithin_left_slice hS hT hH m
  rw [fderivWithin_product_eq_partials hS hT hp (hm.differentiableOn (by simp) p hp)]
  congr 1
  rw [fderivWithin_right_iterated_left_comm hS hT haccS haccT hH m hp]
  let L := (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (n + 1) => P) F).toContinuousLinearEquiv.toContinuousLinearMap
  have hs : ContDiffOn ℝ ∞
      (fun x => iteratedFDerivWithin ℝ (n + 1) (fun y => f (x, y)) T p.2) S :=
    (contDiffOn_iteratedFDerivWithin_right_slice hS hT hf (n + 1)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun x hx => ⟨hx, hp.2⟩)
  have he : (fun x => fderivWithin ℝ (fun y => H (x, y)) T p.2) =
      (fun x => L (iteratedFDerivWithin ℝ (n + 1) (fun y => f (x, y)) T p.2)) := by
    funext x
    exact ((continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (n + 1) => P) F).apply_symm_apply _).symm
  rw [he]
  have hc := L.iteratedFDerivWithin_comp_left (i := m)
    (hs p.1 hp.1) hS hp.1 (by simp)
  dsimp only [Function.comp_def] at hc
  rw [hc]

end RicciFlow.Analysis.Calculus
