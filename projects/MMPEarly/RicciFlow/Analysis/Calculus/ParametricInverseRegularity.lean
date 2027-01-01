/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.SmoothVaryingCompositionContinuity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth spatial regularity and continuous jets of actual local inverse families. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace ParametricInverse

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace P]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem continuous_slice {V : Set E} (hV : IsOpen V) {G : P → E → E}
    (hG : Continuous (fun q : P × V => G q.1 q.2)) (p : P) {y : E} (hy : y ∈ V) :
    ContinuousAt (G p) y := by
  have h : Continuous (fun z : V => G p z) :=
    hG.comp (continuous_const.prodMk continuous_id)
  exact (continuousOn_iff_continuous_domRestrict.mpr h).continuousAt (hV.mem_nhds hy)

/-- A continuous actual inverse branch is smooth wherever the forward derivative is invertible. -/
theorem contDiffOn_of_rightInverse {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V)
    {F G : P → E → E} (hF : ∀ p, ContDiffOn ℝ ∞ (F p) Ω)
    (hG : Continuous (fun q : P × V => G q.1 q.2))
    (hmap : ∀ p, MapsTo (G p) V Ω)
    (hright : ∀ p, ∀ y ∈ V, F p (G p y) = y)
    (hinv : ∀ p, ∀ x ∈ Ω, (fderiv ℝ (F p) x).IsInvertible) (p : P) :
    ContDiffOn ℝ ∞ (G p) V := by
  intro y hy
  have hf := (hF p).contDiffAt (hΩ.mem_nhds (hmap p hy))
  obtain ⟨B, hB⟩ := hinv p _ (hmap p hy)
  have hd : HasFDerivAt (F p) (B : E →L[ℝ] E) (G p y) := by
    rw [hB]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  let e := hf.toOpenPartialHomeomorph (F p) hd (by simp)
  have hsource : G p y ∈ e.source := hf.mem_toOpenPartialHomeomorph_source hd (by simp)
  have htarget : y ∈ e.target := by
    rw [← hright p y hy]
    exact e.map_source hsource
  have hsame : G p =ᶠ[𝓝 y] e.symm := by
    filter_upwards [(continuous_slice hV hG p hy).preimage_mem_nhds
      (e.open_source.mem_nhds hsource), hV.mem_nhds hy] with z hz hzV
    have he : e (G p z) = z := hright p z hzV
    exact (e.left_inv hz).symm.trans (congrArg e.symm he)
  have hs : ContDiffAt ℝ ∞ e.symm y := by
    apply e.contDiffAt_symm htarget
    · change HasFDerivAt (F p) (B : E →L[ℝ] E) (e.symm y)
      rwa [← hsame.eq_of_nhds]
    · change ContDiffAt ℝ ∞ (F p) (e.symm y)
      rwa [← hsame.eq_of_nhds]
  exact (hs.congr_of_eventuallyEq hsame).contDiffWithinAt

omit [CompleteSpace E] in
/-- The actual inverse derivative is operator inversion at the inverse image. -/
theorem fderiv_of_rightInverse {Ω V : Set E} (hΩ : IsOpen Ω) (hV : IsOpen V)
    {F G : P → E → E} (hF : ∀ p, ContDiffOn ℝ ∞ (F p) Ω)
    (hG : Continuous (fun q : P × V => G q.1 q.2))
    (hmap : ∀ p, MapsTo (G p) V Ω)
    (hright : ∀ p, ∀ y ∈ V, F p (G p y) = y)
    (hinv : ∀ p, ∀ x ∈ Ω, (fderiv ℝ (F p) x).IsInvertible)
    (p : P) {y : E} (hy : y ∈ V) :
    fderiv ℝ (G p) y = ContinuousLinearMap.inverse (fderiv ℝ (F p) (G p y)) := by
  obtain ⟨B, hB⟩ := hinv p _ (hmap p hy)
  have hd : HasFDerivAt (F p) (B : E →L[ℝ] E) (G p y) := by
    rw [hB]
    exact (((hF p).contDiffAt (hΩ.mem_nhds (hmap p hy))).differentiableAt
      (by simp)).hasFDerivAt
  have hfg : ∀ᶠ z in 𝓝 y, F p (G p z) = z := by
    filter_upwards [hV.mem_nhds hy] with z hz
    exact hright p z hz
  have hg := HasFDerivAt.of_local_left_inverse (continuous_slice hV hG p hy) hd hfg
  rw [hg.fderiv, ← hB]
  simp

private theorem continuous_taylorComp_upto {X Y Z Q : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [TopologicalSpace Q]
    (p : Q → FormalMultilinearSeries ℝ X Y) (q : Q → FormalMultilinearSeries ℝ Y Z)
    (n : ℕ) (hp : ∀ j ≤ n, Continuous (fun x => p x j))
    (hq : ∀ j ≤ n, Continuous (fun x => q x j)) :
    Continuous (fun x => (q x).taylorComp (p x) n) := by
  apply continuous_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ X Y Z
  change Continuous ((fun z => B z.1 z.2) ∘
    (fun x => (q x c.length, fun i => p x (c.partSize i))))
  exact B.continuous_uncurry_of_multilinear.comp
    ((hq c.length c.length_le).prodMk
      (continuous_pi fun i => hp (c.partSize i) (c.partSize_le i)))

private theorem continuous_inverse_fderiv_jets {Ω : Set E} (hΩ : IsOpen Ω)
    {F : P → E → E} (hF : ∀ p, ContDiffOn ℝ ∞ (F p) Ω)
    (hinv : ∀ p, ∀ x ∈ Ω, (fderiv ℝ (F p) x).IsInvertible)
    (hjet : ∀ j, Continuous (fun q : P × Ω => iteratedFDeriv ℝ j (F q.1) q.2))
    (n : ℕ) :
    Continuous (fun q : P × Ω => iteratedFDeriv ℝ n
      (fun x => ContinuousLinearMap.inverse (fderiv ℝ (F q.1) x)) q.2) := by
  let S : Set (E →L[ℝ] E) := {T | T.IsInvertible}
  have hS : IsOpen S := ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hsmooth : ContDiffOn ℝ ∞ ContinuousLinearMap.inverse S :=
    fun T hT => hT.contDiffAt_map_inverse.contDiffWithinAt
  have hDj (j : ℕ) : Continuous (fun q : P × Ω =>
      iteratedFDeriv ℝ j (fderiv ℝ (F q.1)) q.2) :=
    continuous_iteratedFDeriv_fderiv F hjet j
  have hD : Continuous (fun q : P × Ω => fderiv ℝ (F q.1) q.2) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (continuous_eval_const (0 : Fin 0 → E)).comp (hDj 0)
  let d : P × Ω → S := fun q => ⟨fderiv ℝ (F q.1) q.2, hinv q.1 q.2 q.2.property⟩
  have hd : Continuous d := hD.subtype_mk _
  have hout (j : ℕ) : Continuous (fun q : P × Ω =>
      ftaylorSeries ℝ ContinuousLinearMap.inverse (fderiv ℝ (F q.1) q.2) j) := by
    have h := (continuousOn_iff_continuous_domRestrict.mp
      (hsmooth.continuousOn_iteratedFDerivWithin (m := j) (by simp) hS.uniqueDiffOn)).comp hd
    apply h.congr
    intro q
    exact iteratedFDerivWithin_of_isOpen j hS (d q).property
  apply (FormalMultilinearSeries.continuous_taylorComp _ _ hDj hout n).congr
  intro q
  exact (iteratedFDeriv_comp
    (hinv q.1 q.2 q.2.property).contDiffAt_map_inverse
    (((hF q.1).fderiv_of_isOpen hΩ (m := ∞) (by simp)).contDiffAt
      (hΩ.mem_nhds q.2.property)) (by simp)).symm

/-- Every actual spatial inverse jet is jointly continuous on the same fixed domain. -/
theorem continuous_iteratedFDeriv_of_rightInverse {Ω V : Set E}
    (hΩ : IsOpen Ω) (hV : IsOpen V) {F G : P → E → E}
    (hF : ∀ p, ContDiffOn ℝ ∞ (F p) Ω)
    (hG : Continuous (fun q : P × V => G q.1 q.2))
    (hmap : ∀ p, MapsTo (G p) V Ω)
    (hright : ∀ p, ∀ y ∈ V, F p (G p y) = y)
    (hinv : ∀ p, ∀ x ∈ Ω, (fderiv ℝ (F p) x).IsInvertible)
    (hjet : ∀ j, Continuous (fun q : P × Ω => iteratedFDeriv ℝ j (F q.1) q.2))
    (n : ℕ) : Continuous (fun q : P × V => iteratedFDeriv ℝ n (G q.1) q.2) := by
  have hGs := contDiffOn_of_rightInverse hΩ hV hF hG hmap hright hinv
  let H : P → E → E →L[ℝ] E := fun p x =>
    ContinuousLinearMap.inverse (fderiv ℝ (F p) x)
  have hHs (p : P) : ContDiffOn ℝ ∞ (H p) Ω := by
    intro x hx
    exact ((hinv p x hx).contDiffAt_map_inverse.comp x
      (((hF p).fderiv_of_isOpen hΩ (m := ∞) (by simp)).contDiffAt
        (hΩ.mem_nhds hx))).contDiffWithinAt
  have hHj (j : ℕ) : Continuous (fun q : P × Ω =>
      iteratedFDeriv ℝ j (H q.1) q.2) := continuous_inverse_fderiv_jets hΩ hF hinv hjet j
  let v : P × V → P × Ω := fun q => (q.1, ⟨G q.1 q.2, hmap q.1 q.2.property⟩)
  have hv : Continuous v := continuous_fst.prodMk (hG.subtype_mk _)
  have hout (j : ℕ) : Continuous (fun q : P × V =>
      ftaylorSeries ℝ (H q.1) (G q.1 q.2) j) := (hHj j).comp hv
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
        (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp hG
    | succ n =>
      have hin (j : ℕ) (hj : j ≤ n) : Continuous (fun q : P × V =>
          ftaylorSeries ℝ (G q.1) q.2 j) := ih j (Nat.lt_succ_of_le hj)
      have hc : Continuous (fun q : P × V =>
          iteratedFDeriv ℝ n (H q.1 ∘ G q.1) q.2) := by
        apply (continuous_taylorComp_upto _ _ n hin (fun j _ => hout j)).congr
        intro q
        exact (iteratedFDeriv_comp
          ((hHs q.1).contDiffAt (hΩ.mem_nhds (hmap q.1 q.2.property)))
          ((hGs q.1).contDiffAt (hV.mem_nhds q.2.property)) (by simp)).symm
      apply ((continuousMultilinearCurryRightEquiv' ℝ n E E).symm.continuous.comp hc).congr
      intro q
      rw [iteratedFDeriv_succ_eq_comp_right]
      change (continuousMultilinearCurryRightEquiv' ℝ n E E).symm _ =
        (continuousMultilinearCurryRightEquiv' ℝ n E E).symm _
      congr 1
      have he : H q.1 ∘ G q.1 =ᶠ[𝓝 (q.2 : E)] fderiv ℝ (G q.1) := by
        filter_upwards [hV.mem_nhds q.2.property] with y hy
        exact (fderiv_of_rightInverse hΩ hV hF hG hmap hright hinv q.1 hy).symm
      exact (he.iteratedFDeriv ℝ n).eq_of_nhds

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace P] in
/-- Two actual inverse branches agree wherever both values lie in one injectivity domain. -/
theorem eqOn_of_rightInverse {Ω V W : Set E} {F G H : E → E}
    (hF : InjOn F Ω) (hG : MapsTo G V Ω) (hH : MapsTo H W Ω)
    (hFG : ∀ y ∈ V, F (G y) = y) (hFH : ∀ y ∈ W, F (H y) = y) :
    EqOn G H (V ∩ W) := by
  intro y hy
  exact hF (hG hy.1) (hH hy.2) ((hFG y hy.1).trans (hFH y hy.2).symm)

omit [CompleteSpace E] [TopologicalSpace P] in
/-- Every spatial jet of inverse branches agrees on an open overlap. -/
theorem iteratedFDeriv_eq_of_rightInverse {Ω V W : Set E} (hV : IsOpen V) (hW : IsOpen W)
    {F G H : E → E} (hF : InjOn F Ω) (hG : MapsTo G V Ω) (hH : MapsTo H W Ω)
    (hFG : ∀ y ∈ V, F (G y) = y) (hFH : ∀ y ∈ W, F (H y) = y)
    (n : ℕ) {y : E} (hy : y ∈ V ∩ W) :
    iteratedFDeriv ℝ n G y = iteratedFDeriv ℝ n H y := by
  have he : G =ᶠ[𝓝 y] H := by
    filter_upwards [(hV.inter hW).mem_nhds hy] with z hz
    exact eqOn_of_rightInverse hF hG hH hFG hFH hz
  exact (he.iteratedFDeriv ℝ n).eq_of_nhds

end ParametricInverse
