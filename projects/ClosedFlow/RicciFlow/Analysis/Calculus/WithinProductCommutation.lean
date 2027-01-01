/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.WithinProductDifferential

/-! # Commuting actual partial differentials at closed product faces -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E P F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Actual within partial differentials commute on a product accumulated by its
interior. In particular this includes corners of two closed time intervals. -/
theorem fderivWithin_left_right_comm
    {S : Set E} {T : Set P} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (haccS : S ⊆ closure (interior S)) (haccT : T ⊆ closure (interior T))
    {f : E × P → F} (hf : ContDiffOn ℝ ∞ f (S ×ˢ T))
    {p : E × P} (hp : p ∈ S ×ˢ T) :
    fderivWithin ℝ (fun y => fderivWithin ℝ (fun x => f (x, y)) S p.1) T p.2 =
      (fderivWithin ℝ (fun x => fderivWithin ℝ (fun y => f (x, y)) T p.2) S p.1).flip := by
  let L := (ContinuousLinearMap.compL ℝ E (E × P) F).flip
    (ContinuousLinearMap.inl ℝ E P)
  let R := (ContinuousLinearMap.compL ℝ P (E × P) F).flip
    (ContinuousLinearMap.inr ℝ E P)
  have hd := hf.differentiableOn (by simp)
  have hdd := (hf.fderivWithin (m := ∞) (hS.prod hT) (by simp)).differentiableOn
    (by simp)
  have hleft : EqOn (fun q : E × P => fderivWithin ℝ (fun x => f (x, q.2)) S q.1)
      (fun q => L (fderivWithin ℝ f (S ×ˢ T) q)) (S ×ˢ T) :=
    fun q hq => fderivWithin_left_slice hS hq (hd q hq)
  have hright : EqOn (fun q : E × P => fderivWithin ℝ (fun y => f (q.1, y)) T q.2)
      (fun q => R (fderivWithin ℝ f (S ×ˢ T) q)) (S ×ˢ T) :=
    fun q hq => fderivWithin_right_slice hT hq (hd q hq)
  have hDl : fderivWithin ℝ
      (fun q : E × P => fderivWithin ℝ (fun x => f (x, q.2)) S q.1) (S ×ˢ T) p =
      L.comp (fderivWithin ℝ (fderivWithin ℝ f (S ×ˢ T)) (S ×ˢ T) p) := by
    rw [fderivWithin_congr' hleft hp]
    exact (L.hasFDerivAt.comp_hasFDerivWithinAt p
      (hdd p hp).hasFDerivWithinAt).fderivWithin ((hS.prod hT) p hp)
  have hDr : fderivWithin ℝ
      (fun q : E × P => fderivWithin ℝ (fun y => f (q.1, y)) T q.2) (S ×ˢ T) p =
      R.comp (fderivWithin ℝ (fderivWithin ℝ f (S ×ˢ T)) (S ×ˢ T) p) := by
    rw [fderivWithin_congr' hright hp]
    exact (R.hasFDerivAt.comp_hasFDerivWithinAt p
      (hdd p hp).hasFDerivWithinAt).fderivWithin ((hS.prod hT) p hp)
  have hl := fderivWithin_right_slice hT hp
    ((contDiffOn_fderivWithin_left_slice hS hT hf).differentiableOn (by simp) p hp)
  have hr := fderivWithin_left_slice hS hp
    ((contDiffOn_fderivWithin_right_slice hS hT hf).differentiableOn (by simp) p hp)
  rw [hl, hr, hDl, hDr]
  have hacc : p ∈ closure (interior (S ×ˢ T)) := by
    rw [interior_prod_eq, closure_prod_eq]
    exact ⟨haccS hp.1, haccT hp.2⟩
  have hsym := (hf p hp).isSymmSndFDerivWithinAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
    (hS.prod hT) hacc hp
  apply ContinuousLinearMap.ext
  intro y
  apply ContinuousLinearMap.ext
  intro x
  exact hsym (0, y) (x, 0)

/-- One right partial commutes with every finite left within-jet. The flip only
reorders continuous multilinear arguments and does not change the domain. -/
theorem fderivWithin_right_iterated_left_comm
    {S : Set E} {T : Set P} (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    (haccS : S ⊆ closure (interior S)) (haccT : T ⊆ closure (interior T))
    {f : E × P → F} (hf : ContDiffOn ℝ ∞ f (S ×ˢ T))
    (m : ℕ) {p : E × P} (hp : p ∈ S ×ˢ T) :
    fderivWithin ℝ
      (fun y => iteratedFDerivWithin ℝ m (fun x => f (x, y)) S p.1) T p.2 =
      (iteratedFDerivWithin ℝ m
        (fun x => fderivWithin ℝ (fun y => f (x, y)) T p.2) S p.1).flipLinear := by
  induction m generalizing p with
  | zero =>
    let L :=
      (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hs : ContDiffOn ℝ ∞ (fun y => f (p.1, y)) T :=
      hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨hp.1, hy⟩)
    have hh := (L.hasFDerivAt.comp_hasFDerivWithinAt p.2
      (hs.differentiableOn (by simp) p.2 hp.2).hasFDerivWithinAt).fderivWithin
        (hT p.2 hp.2)
    exact hh
  | succ m ih =>
    let H (q : E × P) := iteratedFDerivWithin ℝ m (fun x => f (x, q.2)) S q.1
    let L := (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (m + 1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let R := (ContinuousLinearMap.flipMultilinearEquiv ℝ
      (fun _ : Fin m => E) P F).symm.toContinuousLinearMap
    have hH : ContDiffOn ℝ ∞ H (S ×ˢ T) :=
      contDiffOn_iteratedFDerivWithin_left_slice hS hT hf m
    have hleft := contDiffOn_fderivWithin_left_slice hS hT hH
    have hl : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ (fun x => H (x, y)) S p.1) T :=
      hleft.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨hp.1, hy⟩)
    have houter := (L.hasFDerivAt.comp_hasFDerivWithinAt p.2
      (hl.differentiableOn (by simp) p.2 hp.2).hasFDerivWithinAt).fderivWithin
        (hT p.2 hp.2)
    change fderivWithin ℝ (fun y => L (fderivWithin ℝ (fun x => H (x, y)) S p.1))
      T p.2 = _
    dsimp only [Function.comp_def] at houter
    rw [houter, fderivWithin_left_right_comm hS hT haccS haccT hH hp]
    have he : EqOn (fun x => fderivWithin ℝ (fun y => H (x, y)) T p.2)
        (fun x => R (iteratedFDerivWithin ℝ m
          (fun z => fderivWithin ℝ (fun y => f (z, y)) T p.2) S x)) S := by
      intro x hx
      exact ih (p := (x, p.2)) ⟨hx, hp.2⟩
    rw [fderivWithin_congr' he hp.1]
    have hr := contDiffOn_fderivWithin_right_slice hS hT hf
    have hjet := contDiffOn_iteratedFDerivWithin_left_slice hS hT hr m
    have hc : ContDiffOn ℝ ∞ (fun x => iteratedFDerivWithin ℝ m
        (fun z => fderivWithin ℝ (fun y => f (z, y)) T p.2) S x) S :=
      hjet.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x hx => ⟨hx, hp.2⟩)
    have hinner := (R.hasFDerivAt.comp_hasFDerivWithinAt p.1
      (hc.differentiableOn (by simp) p.1 hp.1).hasFDerivWithinAt).fderivWithin
        (hS p.1 hp.1)
    dsimp only [Function.comp_def] at hinner
    rw [hinner]
    rfl

end RicciFlow.Analysis.Calculus
