/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.SecondDerivativeBounds
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Images that remain graphs

A parametrized image whose horizontal component is a small Lipschitz perturbation
of the identity is a graph. Reparametrization uses a genuine global inverse; it
does not solve the fixed-point equation for an ambient approximate projection.
The vertical component controls the new graph, so full-coverage estimates can
reset the graph bound independently of the previous graph.
-/
open Set
open scoped NNReal
noncomputable section

namespace LipschitzWith
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : E → E} {c : ℝ≥0}

/-- A perturbation of the identity with Lipschitz constant strictly below one
is a homeomorphism, with the sharp inverse Lipschitz bound. -/
theorem exists_homeomorph_of_sub_id
    (hf : LipschitzWith c (fun x => f x - x)) (hc : c < 1) :
    ∃ e : E ≃ₜ E, (∀ x, e x = f x) ∧ LipschitzWith (1 - c)⁻¹ e.symm := by
  have ha : ApproximatesLinearOn f (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)
      univ c := by
    intro x _ y _
    simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply,
      sub_sub_sub_comm] using hf.norm_sub_le x y
  have hsmall : Subsingleton E ∨
      c < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact Or.inl hE
    · exact Or.inr (by simpa using hc)
  let e := ApproximatesLinearOn.toHomeomorph f ha hsmall
  have he (x : E) : e x = f x := rfl
  refine ⟨e, he, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  have h := hf.norm_sub_le (e.symm x) (e.symm y)
  have hx : f (e.symm x) = x := (he _).symm.trans (e.apply_symm_apply x)
  have hy : f (e.symm y) = y := (he _).symm.trans (e.apply_symm_apply y)
  rw [hx, hy] at h
  have hb : ‖e.symm x - e.symm y‖ ≤
      ‖x - y‖ + ‖(x - e.symm x) - (y - e.symm y)‖ := by
    have hid : (x - y) - ((x - e.symm x) - (y - e.symm y)) =
        e.symm x - e.symm y := by abel
    rw [← hid]
    exact _root_.norm_sub_le _ _
  have hc' : (c : ℝ) < 1 := hc
  have hpos : 0 < 1 - (c : ℝ) := sub_pos.mpr hc'
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one]
  apply (le_inv_mul_iff₀ hpos).mpr
  nlinarith

end LipschitzWith

namespace Homeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {c : ℝ≥0} {n : WithTop ℕ∞}

/-- Smoothness of the inverse follows from a small Lipschitz error from the
identity; invertibility of the derivative is derived, not assumed. -/
theorem contDiff_symm_of_lipschitz_sub_id (e : E ≃ₜ E)
    (he : ContDiff ℝ n e) (hn : 1 ≤ n)
    (hlip : LipschitzWith c (fun x => e x - x)) (hc : c < 1) :
    ContDiff ℝ n e.symm := by
  have hn0 : n ≠ 0 := by intro h; subst n; norm_num at hn
  have hi (x : E) : IsUnit (fderiv ℝ e x) := by
    have hd := ((he.differentiable hn0 x).hasFDerivAt.sub (hasFDerivAt_id x)).le_of_lipschitz hlip
    have hnorm : ‖1 - fderiv ℝ e x‖ < 1 := by
      rw [norm_sub_rev]
      exact lt_of_le_of_lt hd hc
    simpa only [sub_sub_cancel] using IsUnit.one_sub_of_norm_lt_one hnorm
  let D (x : E) : E ≃L[ℝ] E := ContinuousLinearEquiv.unitsEquiv ℝ E (hi x).unit
  have hD (x : E) : (D x : E →L[ℝ] E) = fderiv ℝ e x := by
    change ((hi x).unit : E →L[ℝ] E) = _
    exact (hi x).unit_spec
  exact e.contDiff_symm (fun x => hD x ▸ (he.differentiable hn0 x).hasFDerivAt) he

end Homeomorph

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- A parametrized image with almost-identity horizontal component is a graph.
The new Lipschitz bound depends only on its horizontal and vertical components. -/
theorem exists_lipschitz_graph_of_fst_sub_id {f : E → E × F} {c L : ℝ≥0}
    (hh : LipschitzWith c (fun x => (f x).1 - x)) (hc : c < 1)
    (hv : LipschitzWith L (fun x => (f x).2)) :
    ∃ g : E → F, range f = range (fun x => (x, g x)) ∧
      LipschitzWith (L * (1 - c)⁻¹) g ∧ Function.Injective f := by
  obtain ⟨e, he, hi⟩ := hh.exists_homeomorph_of_sub_id hc
  let g : E → F := fun x => (f (e.symm x)).2
  have hg (x : E) : f x = (e x, g (e x)) := by
    simp only [g, e.symm_apply_apply]
    rw [he]
  refine ⟨g, ?_, hv.comp hi, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, (hg x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, by simpa using hg (e.symm x)⟩
  · intro x y h
    apply e.injective
    rw [he, he]
    exact congrArg Prod.fst h

/-- Smooth graph transport under an almost-identity horizontal parametrization.
This applies to the actual parametrization `x ↦ σ (x, u x)` of an image. -/
theorem exists_contDiff_graph_of_fst_sub_id {f : E → E × F} {c : ℝ≥0}
    {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (hn : 1 ≤ n)
    (hh : LipschitzWith c (fun x => (f x).1 - x)) (hc : c < 1) :
    ∃ g : E → F, ContDiff ℝ n g ∧ range f = range (fun x => (x, g x)) ∧
      Function.Injective f := by
  obtain ⟨e, he, hi⟩ := hh.exists_homeomorph_of_sub_id hc
  have heq : (e : E → E) = fun x => (f x).1 := funext he
  have hce : ContDiff ℝ n e := heq ▸ hf.fst
  have hci := e.contDiff_symm_of_lipschitz_sub_id hce hn (heq ▸ hh) hc
  let g : E → F := fun x => (f (e.symm x)).2
  have hg (x : E) : f x = (e x, g (e x)) := by
    simp only [g, e.symm_apply_apply]
    rw [he]
  refine ⟨g, hf.snd.comp hci, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, (hg x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, by simpa using hg (e.symm x)⟩
  · intro x y h
    apply e.injective
    rw [he, he]
    exact congrArg Prod.fst h

/-- Quantitative twice differentiable graph transport. The bounds are pointwise
at the original parameter, so they apply on a full-coverage region without
assuming small vertical derivatives elsewhere. -/
theorem exists_contDiff_graph_with_derivative_bounds {f : E → E × F} {c : ℝ≥0}
    (hf : ContDiff ℝ 2 f)
    (hh : LipschitzWith c (fun x => (f x).1 - x)) (hc : c < 1) :
    ∃ g : E → F, ContDiff ℝ 2 g ∧ range f = range (fun x => (x, g x)) ∧
      (∀ x, g (f x).1 = (f x).2) ∧
      (∀ x, ‖fderiv ℝ g (f x).1‖ ≤
        ‖fderiv ℝ (fun y => (f y).2) x‖ * ((1 - c)⁻¹ : ℝ≥0)) ∧
      ∀ x, ‖fderiv ℝ (fderiv ℝ g) (f x).1‖ ≤
        ‖fderiv ℝ (fun y => (f y).2) x‖ *
          ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ * (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 3 +
        ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ * (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 2 := by
  obtain ⟨e, he, hi⟩ := hh.exists_homeomorph_of_sub_id hc
  have heq : (e : E → E) = fun x => (f x).1 := funext he
  have hce : ContDiff ℝ 2 e := heq ▸ hf.fst
  have hci := e.contDiff_symm_of_lipschitz_sub_id hce (by norm_num) (heq ▸ hh) hc
  let g : E → F := fun x => (f (e.symm x)).2
  have hg (x : E) : f x = (e x, g (e x)) := by
    simp only [g, e.symm_apply_apply]
    rw [he]
  have hdi (x : E) : ‖fderiv ℝ e.symm x‖ ≤ ((1 - c)⁻¹ : ℝ≥0) :=
    norm_fderiv_le_of_lipschitz ℝ hi
  have hd2i (x : E) : ‖fderiv ℝ (fderiv ℝ e.symm) (e x)‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ *
        (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 3 := by
    apply (e.norm_fderiv_fderiv_symm_le hce hci (e x)).trans
    rw [e.symm_apply_apply, heq]
    gcongr
    exact hdi _
  refine ⟨g, hf.snd.comp hci, ?_, ?_, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, (hg x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, by simpa using hg (e.symm x)⟩
  · intro x
    rw [← he]
    simp only [g, e.symm_apply_apply]
  · intro x
    rw [← he]
    have hd : fderiv ℝ g (e x) =
        (fderiv ℝ (fun y => (f y).2) x).comp (fderiv ℝ e.symm (e x)) := by
      simpa only [e.symm_apply_apply] using
        fderiv_fun_comp (e x) (hf.snd.differentiable (by norm_num) _)
          (hci.differentiable (by norm_num) _)
    rw [hd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hdi _) (norm_nonneg _))
  · intro x
    rw [← he]
    have hbound := norm_fderiv_fderiv_comp_le hci hf.snd (e x)
    simp only [e.symm_apply_apply] at hbound
    apply hbound.trans
    rw [mul_assoc ‖fderiv ℝ (fun y => (f y).2) x‖]
    gcongr
    · exact hd2i x
    · exact hdi (e x)
