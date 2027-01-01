/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ParametricInverse
import RicciFlow.Analysis.Calculus.ParametricInverseRegularity

/-!
# The canonical smooth inverse on a family's full joint image

An injective smooth family with everywhere invertible spatial derivative has
an open joint image and a smooth canonical inverse there. All inverse jets
are continuous in the arbitrary topological parameter. The inverse is the
existing `Function.invFunOn`; its values outside the image are immaterial.
-/

noncomputable section
open Set Metric Filter Topology
open scoped ContDiff

namespace ParametricInverse

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem exists_common_invFunOn_neighborhood
    (F : P → E → E) {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ∀ p, ∀ x ∈ Ω, DifferentiableAt ℝ (F p) x)
    (hF : ContinuousOn (Function.uncurry F) (univ ×ˢ Ω))
    (hDF : ContinuousOn (fun q : P × E => fderiv ℝ (F q.1) q.2) (univ ×ˢ Ω))
    (hinj : ∀ p, InjOn (F p) Ω)
    {p₀ : P} {a : E} (ha : a ∈ Ω) (A : E ≃L[ℝ] E)
    (hA : fderiv ℝ (F p₀) a = A.toContinuousLinearMap) :
    ∃ U : Set P, ∃ V : Set E, IsOpen U ∧ p₀ ∈ U ∧ IsOpen V ∧ F p₀ a ∈ V ∧
      (∀ p ∈ U, V ⊆ F p '' Ω) ∧
      ContinuousOn (fun q : P × E => Function.invFunOn (F q.1) Ω q.2) (U ×ˢ V) := by
  obtain ⟨r, hr, U, hU, hp₀, hball, hV, hy₀, _, _, G, hG, hright, _, _, _⟩ :=
    exists_common_inverse F hΩ ha p₀ hf hF hDF A hA
  let V := target A (F p₀ a) r
  have hmap (p : P) (hp : p ∈ U) {y : E} (hy : y ∈ V) : G p y ∈ Ω :=
    hball ((closedBall_subset_closedBall (by linarith : r / 2 ≤ 2 * r))
      (ball_subset_closedBall (hright p hp y hy).1))
  have he (q : P × E) (hq : q ∈ U ×ˢ V) :
      Function.invFunOn (F q.1) Ω q.2 = G q.1 q.2 := by
    have hw : ∃ x ∈ Ω, F q.1 x = q.2 := ⟨G q.1 q.2, hmap q.1 hq.1 hq.2,
      (hright q.1 hq.1 q.2 hq.2).2.1⟩
    exact hinj q.1 (Function.invFunOn_mem hw) (hmap q.1 hq.1 hq.2)
      ((Function.invFunOn_eq hw).trans (hright q.1 hq.1 q.2 hq.2).2.1.symm)
  refine ⟨U, V, hU, hp₀, hV, hy₀, ?_, hG.congr he⟩
  intro p hp y hy
  exact ⟨G p y, hmap p hp hy, (hright p hp y hy).2.1⟩

/-- The canonical inverse of an injective smooth family is smooth on its
entire joint image, which is open. The same image supports every inverse jet.
The parameter is only topological; no conclusion concerns exterior values
of `invFunOn`, and the empty source domain is allowed. -/
theorem invFunOn_smoothOn_joint_image (F : P → E → E) {Ω : Set E}
    (hΩ : IsOpen Ω) (hF : ∀ p, ContDiffOn ℝ ∞ (F p) Ω)
    (hjet : ∀ j, ContinuousOn
      (fun q : P × E => iteratedFDeriv ℝ j (F q.1) q.2) (univ ×ˢ Ω))
    (hinj : ∀ p, InjOn (F p) Ω)
    (hinv : ∀ p, ∀ x ∈ Ω, (fderiv ℝ (F p) x).IsInvertible) :
    IsOpen {q : P × E | q.2 ∈ F q.1 '' Ω} ∧
      (∀ p, ContDiffOn ℝ ∞ (Function.invFunOn (F p) Ω) (F p '' Ω)) ∧
      (∀ j, ContinuousOn (fun q : P × E =>
        iteratedFDeriv ℝ j (Function.invFunOn (F q.1) Ω) q.2)
          {q | q.2 ∈ F q.1 '' Ω}) ∧
      (∀ p, ∀ y ∈ F p '' Ω,
        Function.invFunOn (F p) Ω y ∈ Ω ∧ F p (Function.invFunOn (F p) Ω y) = y) ∧
      (∀ p, ∀ x ∈ Ω, Function.invFunOn (F p) Ω (F p x) = x) ∧
      (∀ p, ∀ y ∈ F p '' Ω, fderiv ℝ (Function.invFunOn (F p) Ω) y =
        (fderiv ℝ (F p) (Function.invFunOn (F p) Ω y)).inverse) := by
  have hvalue : ContinuousOn (Function.uncurry F) (univ ×ˢ Ω) := by
    simpa only [Function.uncurry_def, Function.comp_def, iteratedFDeriv_zero_apply] using
      (continuous_eval_const (0 : Fin 0 → E)).comp_continuousOn (hjet 0)
  have hderiv : ContinuousOn (fun q : P × E => fderiv ℝ (F q.1) q.2) (univ ×ˢ Ω) := by
    apply ((continuousMultilinearCurryFin1 ℝ E E).continuous.comp_continuousOn (hjet 1)).congr
    intro q _
    ext v
    simp
  let G : P → E → E := fun p => Function.invFunOn (F p) Ω
  have hright (p : P) {y : E} (hy : y ∈ F p '' Ω) : G p y ∈ Ω ∧ F p (G p y) = y :=
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hlocal (q : P × E) (hq : q.2 ∈ F q.1 '' Ω) :
      ∃ U : Set P, ∃ V : Set E, IsOpen U ∧ q.1 ∈ U ∧ IsOpen V ∧ q.2 ∈ V ∧
        (∀ p ∈ U, V ⊆ F p '' Ω) ∧
        (∀ p ∈ U, ContDiffOn ℝ ∞ (G p) V) ∧
        (∀ j, ContinuousOn (fun z : P × E => iteratedFDeriv ℝ j (G z.1) z.2) (U ×ˢ V)) ∧
        (∀ p ∈ U, ∀ y ∈ V,
          fderiv ℝ (G p) y = (fderiv ℝ (F p) (G p y)).inverse) := by
    obtain ⟨a, ha, he⟩ := hq
    obtain ⟨A, hA⟩ := hinv q.1 a ha
    obtain ⟨U, V, hU, hp, hV, hy, hcover, hcont⟩ :=
      exists_common_invFunOn_neighborhood F hΩ
        (fun p x hx => ((hF p).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
        hvalue hderiv hinj ha A hA.symm
    have hc : Continuous (fun z : U × V => G z.1 z.2) :=
      hcont.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
        (fun z => ⟨z.1.property, z.2.property⟩)
    have hmap (p : U) : MapsTo (G p) V Ω :=
      fun _ hy => (hright p (hcover p p.property hy)).1
    have hri (p : U) (y : E) (hy : y ∈ V) : F p (G p y) = y :=
      (hright p (hcover p p.property hy)).2
    have hj (j : ℕ) : Continuous (fun z : U × Ω => iteratedFDeriv ℝ j (F z.1) z.2) :=
      (hjet j).comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
        (fun z => ⟨mem_univ _, z.2.property⟩)
    refine ⟨U, V, hU, hp, hV, he ▸ hy, hcover, ?_, ?_, ?_⟩
    · intro p hp
      exact contDiffOn_of_rightInverse hΩ hV (fun p : U => hF p) hc hmap hri
        (fun p : U => hinv p) ⟨p, hp⟩
    · intro j
      have hjc := continuous_iteratedFDeriv_of_rightInverse hΩ hV
        (fun p : U => hF p) hc hmap hri (fun p : U => hinv p) hj j
      apply continuousOn_iff_continuous_domRestrict.mpr
      exact hjc.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk
        (fun z : U ×ˢ V => z.property.1)).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk
            (fun z : U ×ˢ V => z.property.2)))
    · intro p hp y hy
      exact fderiv_of_rightInverse hΩ hV (fun p : U => hF p) hc hmap hri
        (fun p : U => hinv p) ⟨p, hp⟩ hy
  refine ⟨?_, ?_, ?_, fun p y hy => hright p hy,
    fun p x hx => (hinj p).leftInvOn_invFunOn hx, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro q hq
    obtain ⟨U, V, hU, hp, hV, hy, hcover, _⟩ := hlocal q hq
    exact mem_of_superset ((hU.prod hV).mem_nhds ⟨hp, hy⟩)
      (fun z hz => hcover z.1 hz.1 hz.2)
  · intro p y hy
    obtain ⟨U, V, _, hp, hV, hyV, _, hs, _⟩ := hlocal (p, y) hy
    exact ((hs p hp).contDiffAt (hV.mem_nhds hyV)).contDiffWithinAt
  · intro j q hq
    obtain ⟨U, V, hU, hp, hV, hy, _, _, hj, _⟩ := hlocal q hq
    exact ((hj j).continuousAt ((hU.prod hV).mem_nhds ⟨hp, hy⟩)).continuousWithinAt
  · intro p y hy
    obtain ⟨U, V, _, hp, _, hyV, _, _, _, hd⟩ := hlocal (p, y) hy
    exact hd p hp y hyV

end ParametricInverse
