/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.LocalGraphTransform
import Mathlib.Analysis.Normed.Operator.Prod

/-! # A graph under a first-order perturbation with pointwise comparator bounds

One local inverse gives the same graph and its pointwise comparator height
and derivative estimates. The former uniform statement is a specialization.

Source: Chow--Jiang--Naber, Chapter6, l:reifenberg:first_order_weighted_graph
and c:reifenberg:intrinsic_graph_partial_coverage, working revision V195.
-/

noncomputable section
open Set Metric ContinuousLinearMap
open scoped NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- One actual graph retains pointwise comparator height and slope bounds on its
whole horizontal image. This permits several estimates, including a partial
coverage recurrence and a full coverage reset, for the same graph witness. -/
theorem exists_contDiffOn_graph_of_first_order_perturbation_with_pointwise_bounds
    {f f₀ : E → E × F} {U : Set E} {n : WithTop ℕ∞}
    {c₀ e₁ : ℝ≥0} {e₀ : ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U)
    (hf : ContDiffOn ℝ n f U) (hf₀ : DifferentiableOn ℝ f₀ U) (hn : 1 ≤ n)
    (hc : c₀ + e₁ < 1)
    (herr₀ : ∀ x ∈ U, ‖f x - f₀ x‖ ≤ e₀)
    (herr₁ : ∀ x ∈ U, ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ ≤ e₁)
    (hH₀ : ∀ x ∈ U, ‖fderiv ℝ (fun y => (f₀ y).1 - y) x‖ ≤ c₀) :
    let H : E → E := fun x => (f x).1
    ∃ g : E → F, ContDiffOn ℝ n g (H '' U) ∧
      f '' U = (H '' U).graphOn g ∧
      (∀ x ∈ U, g (H x) = (f x).2) ∧
      (∀ x ∈ U, ‖g (H x)‖ ≤ ‖(f₀ x).2‖ + e₀) ∧
      (∀ x ∈ U, ‖fderiv ℝ g (H x)‖ ≤
        (‖fderiv ℝ (fun y => (f₀ y).2) x‖ + e₁) / (1 - (c₀ : ℝ) - e₁)) ∧
      InjOn f U ∧ IsOpen (H '' U) ∧
      LipschitzOnWith (c₀ + e₁) (fun x => H x - x) U ∧
      ∀ (a : E) (t : ℝ), 0 ≤ t → closedBall a t ⊆ U →
        closedBall a ((1 - (c₀ : ℝ) - e₁) * t - dist (f₀ a).1 a - e₀) ⊆ H '' U := by
  let H : E → E := fun x => (f x).1
  let V : E → F := fun x => (f x).2
  have hn0 : n ≠ 0 := by intro h; subst n; norm_num at hn
  have hdf (x : E) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt hn0
  have hdf₀ (x : E) (hx : x ∈ U) : DifferentiableAt ℝ f₀ x :=
    hf₀.differentiableAt (hU.mem_nhds hx)
  have hdsub (x : E) (hx : x ∈ U) :
      DifferentiableAt ℝ (fun y => f y - f₀ y) x := (hdf x hx).sub (hdf₀ x hx)
  have hde (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fun y => f y - f₀ y) x‖ ≤ e₁ := by
    rw [fderiv_fun_sub (hdf x hx) (hdf₀ x hx)]
    exact herr₁ x hx
  have hdeH (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fun y => (f y - f₀ y).1) x‖ ≤ e₁ := by
    rw [fderiv.fst (hdsub x hx)]
    apply (opNorm_comp_le _ _).trans
    calc
      _ ≤ 1 * ‖fderiv ℝ (fun y => f y - f₀ y) x‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ E F) (norm_nonneg _)
      _ ≤ e₁ := by simpa only [one_mul] using hde x hx
  have hdeV (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fun y => (f y - f₀ y).2) x‖ ≤ e₁ := by
    rw [fderiv.snd (hdsub x hx)]
    apply (opNorm_comp_le _ _).trans
    calc
      _ ≤ 1 * ‖fderiv ℝ (fun y => f y - f₀ y) x‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_snd_le ℝ E F) (norm_nonneg _)
      _ ≤ e₁ := by simpa only [one_mul] using hde x hx
  have hH (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ (fun y => H y - y) x‖ ≤ (c₀ + e₁ : ℝ≥0) := by
    have heq : (fun y => H y - y) =
        fun y => ((f₀ y).1 - y) + (f y - f₀ y).1 := by
      funext y
      simp only [H, Prod.fst_sub]
      abel
    rw [heq, fderiv_fun_add
      (show DifferentiableAt ℝ (fun y => (f₀ y).1 - y) x from
        (hdf₀ x hx).fst.sub differentiableAt_id)
      ((hdsub x hx).fst)]
    exact (norm_add_le _ _).trans (add_le_add (hH₀ x hx) (hdeH x hx))
  have hHl : LipschitzOnWith (c₀ + e₁) (fun x => H x - x) U :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => (hdf x hx).fst.sub differentiableAt_id) hH hUc
  have hV (x : E) (hx : x ∈ U) :
      ‖fderiv ℝ V x‖ ≤ ‖fderiv ℝ (fun y => (f₀ y).2) x‖ + e₁ := by
    have heq : V = fun y => (f₀ y).2 + (f y - f₀ y).2 := by
      funext y
      simp only [V, Prod.snd_sub]
      abel
    rw [heq, fderiv_fun_add (hdf₀ x hx).snd
      ((hdsub x hx).snd)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hdeV x hx))
  obtain ⟨g, hg, himage, hparam, hg1, hinj⟩ :=
    exists_contDiffOn_graph_with_fderiv_bound hU hf hn hHl hc
  have hcR : (c₀ : ℝ) + (e₁ : ℝ) < 1 := by exact_mod_cast hc
  have hpos : 0 < 1 - (c₀ : ℝ) - (e₁ : ℝ) := by linarith
  have hcoe : (((1 - (c₀ + e₁))⁻¹ : ℝ≥0) : ℝ) =
      (1 - (c₀ : ℝ) - (e₁ : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one, NNReal.coe_add]
    congr 1
    ring
  refine ⟨g, hg, himage, hparam, ?_, ?_, hinj, ?_, hHl, ?_⟩
  · intro x hx
    rw [hparam x hx]
    have herror : ‖(f x).2 - (f₀ x).2‖ ≤ e₀ := by
      simpa only [Prod.snd_sub] using (norm_snd_le (f x - f₀ x)).trans (herr₀ x hx)
    have ht := norm_le_norm_sub_add ((f x).2) ((f₀ x).2)
    linarith
  · intro x hx
    apply (hg1 x hx).trans
    rw [hcoe, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hV x hx) (inv_nonneg.mpr hpos.le)
  · apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    have hct : 0 < (1 - ((c₀ + e₁ : ℝ≥0) : ℝ)) * t :=
      mul_pos (sub_pos.mpr (by exact_mod_cast hc)) ht
    exact Metric.mem_nhds_iff.mpr ⟨_, hct,
      ball_subset_closedBall.trans (hHl.closedBall_subset_image_of_sub_id ht.le hball)⟩
  · intro a t ht hball
    have ha : a ∈ U := hball (mem_closedBall_self ht)
    have herror : dist (H a) (f₀ a).1 ≤ e₀ := by
      simpa only [H, dist_eq_norm, Prod.fst_sub] using
        (norm_fst_le (f a - f₀ a)).trans (herr₀ a ha)
    have hdisp : dist (H a) a ≤ dist (f₀ a).1 a + e₀ := by
      have hh := dist_triangle (H a) (f₀ a).1 a
      linarith
    apply (closedBall_subset_closedBall ?_).trans
      (hHl.closedBall_subset_image_of_sub_id_centered ht hball)
    simp only [NNReal.coe_add]
    nlinarith


/-- A value and first-derivative perturbation of a controlled parametrized image
is a graph on its exact horizontal image. Height and slope reset on the supplied
subset, and the same horizontal map covers the explicitly reduced closed ball.
No second derivative, extension, or separately selected comparator graph is used. -/
theorem exists_contDiffOn_graph_of_first_order_perturbation
    {f f₀ : E → E × F} {U A : Set E} {n : WithTop ℕ∞}
    {c₀ e₁ : ℝ≥0} {e₀ h₀ v₀ : ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hf : ContDiffOn ℝ n f U) (hf₀ : DifferentiableOn ℝ f₀ U) (hn : 1 ≤ n)
    (hc : c₀ + e₁ < 1)
    (herr₀ : ∀ x ∈ U, ‖f x - f₀ x‖ ≤ e₀)
    (herr₁ : ∀ x ∈ U, ‖fderiv ℝ f x - fderiv ℝ f₀ x‖ ≤ e₁)
    (hH₀ : ∀ x ∈ U, ‖fderiv ℝ (fun y => (f₀ y).1 - y) x‖ ≤ c₀)
    (hV₀ : ∀ x ∈ A, ‖(f₀ x).2‖ ≤ h₀)
    (hDV₀ : ∀ x ∈ A, ‖fderiv ℝ (fun y => (f₀ y).2) x‖ ≤ v₀) :
    let H : E → E := fun x => (f x).1
    ∃ g : E → F, ContDiffOn ℝ n g (H '' U) ∧
      f '' U = (H '' U).graphOn g ∧
      (∀ x ∈ U, g (H x) = (f x).2) ∧
      (∀ x ∈ A, ‖g (H x)‖ ≤ h₀ + e₀) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (H x)‖ ≤
        (v₀ + e₁) / (1 - (c₀ : ℝ) - e₁)) ∧
      InjOn f U ∧ IsOpen (H '' U) ∧
      LipschitzOnWith (c₀ + e₁) (fun x => H x - x) U ∧
      ∀ (a : E) (t : ℝ), 0 ≤ t → closedBall a t ⊆ U →
        closedBall a ((1 - (c₀ : ℝ) - e₁) * t - dist (f₀ a).1 a - e₀) ⊆ H '' U := by
  obtain ⟨g, hg, hi, hp, hh, hd, hinj, hopen, hlip, hcov⟩ :=
    exists_contDiffOn_graph_of_first_order_perturbation_with_pointwise_bounds
      hU hUc hf hf₀ hn hc herr₀ herr₁ hH₀
  have hcR : (c₀ : ℝ) + (e₁ : ℝ) < 1 := by exact_mod_cast hc
  have hpos : 0 < 1 - (c₀ : ℝ) - (e₁ : ℝ) := by linarith
  refine ⟨g, hg, hi, hp, ?_, ?_, hinj, hopen, hlip, hcov⟩
  · intro x hx
    exact (hh x (hAU hx)).trans (add_le_add (hV₀ x hx) le_rfl)
  · intro x hx
    exact (hd x (hAU hx)).trans
      (div_le_div_of_nonneg_right (add_le_add (hDV₀ x hx) le_rfl) hpos.le)

end
