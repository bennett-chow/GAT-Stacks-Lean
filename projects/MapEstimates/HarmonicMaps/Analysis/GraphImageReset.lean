/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.LocalGraphTransform
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Graph improvement on a full-coverage region

Consider the ambient map `(x,y) ↦ (x + h(x,y), v(x,y))`. A small horizontal
error gives a global graph parametrization. On any region where both derivatives
of the vertical component are small, the new graph has small first and second
derivatives independently of the previous bounds, provided those previous bounds
are at most one. No vertical smallness is required outside that region.

These are coordinate-level estimates. Establishing them for the book's actual
partition and projection maps, with the required domain margins, is a separate step.
-/
open Set ContinuousLinearMap
open scoped NNReal
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompleteSpace E] in
private theorem norm_fderiv_graph_le_one {u : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (h : ‖fderiv ℝ u x‖ ≤ 1) :
    ‖fderiv ℝ (fun y => (y, u y)) x‖ ≤ 1 := by
  have hd := differentiableAt_id.fderiv_prodMk (hu.differentiableAt (by norm_num))
  simp only [id_eq, fderiv_id] at hd
  rw [hd, opNorm_prod, Prod.norm_def]
  exact max_le (ContinuousLinearMap.norm_id_le) h

omit [CompleteSpace E] in
private theorem norm_fderiv_fderiv_graph_le {u : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    ‖fderiv ℝ (fderiv ℝ (fun y => (y, u y))) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  have hid : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
    funext fun _ => fderiv_id
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have heq := contDiffAt_id.fderiv_fderiv_prodMk_apply hu v w
  simp only [id_eq] at heq
  rw [heq]
  change ‖(fderiv ℝ (fderiv ℝ (id : E → E)) x v w,
    fderiv ℝ (fderiv ℝ u) x v w)‖ ≤ _
  rw [hid, fderiv_const_apply]
  simpa only [zero_apply, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] using
    le_opNorm₂ (fderiv ℝ (fderiv ℝ u) x) v w

/-- A unit-scale `C²` graph-reset estimate for an actual ambient image. Bounds on
the vertical component are needed only on `A`, while the horizontal error controls
the global change of parameter. The curvature bound is `2δ/(1-c)^3`. -/
theorem exists_contDiff_graph_image_with_reset
    {u : E → F} {h : E × F → E} {v : E × F → F} {A : Set E} {c : ℝ≥0} {δ : ℝ}
    (hu : ContDiff ℝ 2 u) (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v)
    (hc : c < 1) (hδ : 0 ≤ δ)
    (hu1 : ∀ x, ‖fderiv ℝ u x‖ ≤ 1)
    (hu2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1)
    (hh1 : ∀ x, ‖fderiv ℝ h (x, u x)‖ ≤ c)
    (hh2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ h) (x, u x)‖ ≤ c)
    (hv1 : ∀ x ∈ A, ‖fderiv ℝ v (x, u x)‖ ≤ δ)
    (hv2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ v) (x, u x)‖ ≤ δ) :
    ∃ g : E → F, ContDiff ℝ 2 g ∧
      range (fun x => (x + h (x, u x), v (x, u x))) = range (fun x => (x, g x)) ∧
      (∀ x, g (x + h (x, u x)) = v (x, u x)) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (x + h (x, u x))‖ ≤ δ / (1 - (c : ℝ))) ∧
      ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ g) (x + h (x, u x))‖ ≤
        2 * δ / (1 - (c : ℝ)) ^ 3 := by
  let R : E → E × F := fun x => (x, u x)
  have hR : ContDiff ℝ 2 R := contDiff_id.prodMk hu
  have hR1 (x : E) : ‖fderiv ℝ R x‖ ≤ 1 := norm_fderiv_graph_le_one hu.contDiffAt (hu1 x)
  have hR2 (x : E) (hx : x ∈ A) : ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ 1 :=
    (norm_fderiv_fderiv_graph_le hu.contDiffAt).trans (hu2 x hx)
  have hH : ContDiff ℝ 2 (h ∘ R) := hh.comp hR
  have hH1 (x : E) : ‖fderiv ℝ (h ∘ R) x‖ ≤ c := by
    rw [fderiv_comp x (hh.differentiable (by norm_num) _) (hR.differentiable (by norm_num) _)]
    calc
      _ ≤ ‖fderiv ℝ h (R x)‖ * ‖fderiv ℝ R x‖ := opNorm_comp_le _ _
      _ ≤ (c : ℝ) * 1 := mul_le_mul (hh1 x) (hR1 x) (norm_nonneg _) c.coe_nonneg
      _ = _ := mul_one _
  have hHlip : LipschitzWith c (h ∘ R) :=
    lipschitzWith_of_nnnorm_fderiv_le (hH.differentiable (by norm_num)) hH1
  let f : E → E × F := fun x => (x + h (R x), v (R x))
  have hf : ContDiff ℝ 2 f := (contDiff_id.add hH).prodMk (hv.comp hR)
  have hfl : LipschitzWith c (fun x => (f x).1 - x) := by
    simpa only [f, add_sub_cancel_left, Function.comp_def] using hHlip
  obtain ⟨g, hg, hrange, hgv, hg1, hg2⟩ :=
    exists_contDiff_graph_with_derivative_bounds hf hfl hc
  have hpos : 0 < 1 - (c : ℝ) := sub_pos.mpr hc
  have hcoe : (((1 - c)⁻¹ : ℝ≥0) : ℝ) = (1 - (c : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one]
  have hV1 (x : E) (hx : x ∈ A) : ‖fderiv ℝ (fun y => (f y).2) x‖ ≤ δ := by
    change ‖fderiv ℝ (v ∘ R) x‖ ≤ δ
    rw [fderiv_comp x (hv.differentiable (by norm_num) _) (hR.differentiable (by norm_num) _)]
    calc
      _ ≤ ‖fderiv ℝ v (R x)‖ * ‖fderiv ℝ R x‖ := opNorm_comp_le _ _
      _ ≤ δ * 1 := mul_le_mul (hv1 x hx) (hR1 x) (norm_nonneg _) hδ
      _ = _ := mul_one _
  have hV2 (x : E) (hx : x ∈ A) :
      ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ ≤ 2 * δ := by
    apply (norm_fderiv_fderiv_comp_le hR hv x).trans
    calc
      _ ≤ δ * 1 + δ * 1 ^ 2 := by gcongr; exacts [hv1 x hx, hR2 x hx, hv2 x hx, hR1 x]
      _ = _ := by ring
  have hH2 (x : E) (hx : x ∈ A) :
      ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ ≤ 2 * (c : ℝ) := by
    change ‖fderiv ℝ (fderiv ℝ (fun y => y + (h ∘ R) y)) x‖ ≤ _
    rw [fderiv_fderiv_id_add hH]
    apply (norm_fderiv_fderiv_comp_le hR hh x).trans
    calc
      _ ≤ (c : ℝ) * 1 + (c : ℝ) * 1 ^ 2 := by
        gcongr
        exacts [hh1 x, hR2 x hx, hh2 x hx, hR1 x]
      _ = _ := by ring
  refine ⟨g, hg, hrange, hgv, ?_, ?_⟩
  · intro x hx
    apply (hg1 x).trans
    rw [hcoe, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hV1 x hx) (inv_nonneg.mpr hpos.le)
  · intro x hx
    apply (hg2 x).trans
    rw [hcoe]
    calc
      _ ≤ δ * (2 * (c : ℝ)) * ((1 - (c : ℝ))⁻¹) ^ 3 +
          (2 * δ) * ((1 - (c : ℝ))⁻¹) ^ 2 := by
        gcongr
        exacts [hV1 x hx, hH2 x hx, hV2 x hx]
      _ = _ := by field_simp; ring

/-- Local graph reset on a convex open parameter patch. The target is the exact
horizontal image, and no global extension of the input graph is assumed. -/
theorem exists_contDiffOn_graph_image_with_reset_at_scale
    {u : E → F} {h : E × F → E} {v : E × F → F} {U A : Set E} {c : ℝ≥0} {δ r : ℝ} (hr : 0 < r)
    (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v)
    (hc : c < 1) (hδ : 0 ≤ δ)
    (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hu2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1 / r)
    (hh1 : ∀ x ∈ U, ‖fderiv ℝ h (x, u x)‖ ≤ c)
    (hh2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ h) (x, u x)‖ ≤ (c : ℝ) / r)
    (hv1 : ∀ x ∈ A, ‖fderiv ℝ v (x, u x)‖ ≤ δ)
    (hv2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ v) (x, u x)‖ ≤ δ / r) :
    ∃ g : E → F, ContDiffOn ℝ 2 g ((fun x => x + h (x, u x)) '' U) ∧
      (fun x => (x + h (x, u x), v (x, u x))) '' U =
        ((fun x => x + h (x, u x)) '' U).graphOn g ∧
      (∀ x ∈ U, g (x + h (x, u x)) = v (x, u x)) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (x + h (x, u x))‖ ≤ δ / (1 - (c : ℝ))) ∧
      (∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ g) (x + h (x, u x))‖ ≤
        2 * δ / (r * (1 - (c : ℝ)) ^ 3)) ∧
      LipschitzOnWith c (fun x => h (x, u x)) U := by
  let R : E → E × F := fun x => (x, u x)
  have hR : ContDiffOn ℝ 2 R U := contDiffOn_id.prodMk hu
  have hRa (x : E) (hx : x ∈ U) : ContDiffAt ℝ 2 R x :=
    hR.contDiffAt (hU.mem_nhds hx)
  have hR1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ R x‖ ≤ 1 :=
    norm_fderiv_graph_le_one (hu.contDiffAt (hU.mem_nhds hx)) (hu1 x hx)
  have hR2 (x : E) (hx : x ∈ A) : ‖fderiv ℝ (fderiv ℝ R) x‖ ≤ 1 / r :=
    (norm_fderiv_fderiv_graph_le (hu.contDiffAt (hU.mem_nhds (hAU hx)))).trans (hu2 x hx)
  have hH : ContDiffOn ℝ 2 (h ∘ R) U := hh.comp_contDiffOn hR
  have hH1 (x : E) (hx : x ∈ U) : ‖fderiv ℝ (h ∘ R) x‖ ≤ c := by
    rw [fderiv_comp x (hh.differentiable (by norm_num) _)
      ((hRa x hx).differentiableAt (by norm_num))]
    calc
      _ ≤ ‖fderiv ℝ h (R x)‖ * ‖fderiv ℝ R x‖ := opNorm_comp_le _ _
      _ ≤ (c : ℝ) * 1 := mul_le_mul (hh1 x hx) (hR1 x hx) (norm_nonneg _) c.coe_nonneg
      _ = _ := mul_one _
  have hHlip : LipschitzOnWith c (h ∘ R) U :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x hx => (hH.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)) hH1 hUc
  let f : E → E × F := fun x => (x + h (R x), v (R x))
  have hf : ContDiffOn ℝ 2 f U :=
    (contDiffOn_id.add hH).prodMk (hv.comp_contDiffOn hR)
  have hfl : LipschitzOnWith c (fun x => (f x).1 - x) U := by
    simpa only [f, add_sub_cancel_left, Function.comp_def] using hHlip
  obtain ⟨g, hg, hrange, hgv, hg1, hg2, _⟩ :=
    exists_contDiffOn_graph_with_derivative_bounds hU hf hfl hc
  have hpos : 0 < 1 - (c : ℝ) := sub_pos.mpr hc
  have hcoe : (((1 - c)⁻¹ : ℝ≥0) : ℝ) = (1 - (c : ℝ))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_sub hc.le, NNReal.coe_one]
  have hV1 (x : E) (hx : x ∈ A) : ‖fderiv ℝ (fun y => (f y).2) x‖ ≤ δ := by
    change ‖fderiv ℝ (v ∘ R) x‖ ≤ δ
    rw [fderiv_comp x (hv.differentiable (by norm_num) _)
      ((hRa x (hAU hx)).differentiableAt (by norm_num))]
    calc
      _ ≤ ‖fderiv ℝ v (R x)‖ * ‖fderiv ℝ R x‖ := opNorm_comp_le _ _
      _ ≤ δ * 1 := mul_le_mul (hv1 x hx) (hR1 x (hAU hx)) (norm_nonneg _) hδ
      _ = _ := mul_one _
  have hV2 (x : E) (hx : x ∈ A) :
      ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ ≤ 2 * δ / r := by
    apply ((hRa x (hAU hx)).norm_fderiv_fderiv_comp_le hv.contDiffAt).trans
    calc
      _ ≤ δ * (1 / r) + (δ / r) * 1 ^ 2 := by
        gcongr
        exacts [hv1 x hx, hR2 x hx, hv2 x hx, hR1 x (hAU hx)]
      _ = _ := by ring
  have hH2 (x : E) (hx : x ∈ A) :
      ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ ≤ 2 * (c : ℝ) / r := by
    change ‖fderiv ℝ (fderiv ℝ (fun y => y + (h ∘ R) y)) x‖ ≤ _
    rw [(hH.contDiffAt (hU.mem_nhds (hAU hx))).fderiv_fderiv_id_add]
    apply ((hRa x (hAU hx)).norm_fderiv_fderiv_comp_le hh.contDiffAt).trans
    calc
      _ ≤ (c : ℝ) * (1 / r) + ((c : ℝ) / r) * 1 ^ 2 := by
        gcongr
        exacts [hh1 x (hAU hx), hR2 x hx, hh2 x hx, hR1 x (hAU hx)]
      _ = _ := by ring
  refine ⟨g, hg, hrange, hgv, ?_, ?_, hHlip⟩
  · intro x hx
    apply (hg1 x (hAU hx)).trans
    rw [hcoe, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hV1 x hx) (inv_nonneg.mpr hpos.le)
  · intro x hx
    apply (hg2 x (hAU hx)).trans
    rw [hcoe]
    calc
      _ ≤ δ * (2 * (c : ℝ) / r) * ((1 - (c : ℝ))⁻¹) ^ 3 +
          (2 * δ / r) * ((1 - (c : ℝ))⁻¹) ^ 2 := by
        gcongr
        exacts [hV1 x hx, hH2 x hx, hV2 x hx]
      _ = _ := by field_simp; ring

/-- Unit-scale local graph reset on a convex open parameter patch. The target is the exact
horizontal image, and no global extension of the input graph is assumed. -/
theorem exists_contDiffOn_graph_image_with_reset
    {u : E → F} {h : E × F → E} {v : E × F → F} {U A : Set E} {c : ℝ≥0} {δ : ℝ}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hAU : A ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hh : ContDiff ℝ 2 h) (hv : ContDiff ℝ 2 v)
    (hc : c < 1) (hδ : 0 ≤ δ)
    (hu1 : ∀ x ∈ U, ‖fderiv ℝ u x‖ ≤ 1)
    (hu2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 1)
    (hh1 : ∀ x ∈ U, ‖fderiv ℝ h (x, u x)‖ ≤ c)
    (hh2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ h) (x, u x)‖ ≤ c)
    (hv1 : ∀ x ∈ A, ‖fderiv ℝ v (x, u x)‖ ≤ δ)
    (hv2 : ∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ v) (x, u x)‖ ≤ δ) :
    ∃ g : E → F, ContDiffOn ℝ 2 g ((fun x => x + h (x, u x)) '' U) ∧
      (fun x => (x + h (x, u x), v (x, u x))) '' U =
        ((fun x => x + h (x, u x)) '' U).graphOn g ∧
      (∀ x ∈ U, g (x + h (x, u x)) = v (x, u x)) ∧
      (∀ x ∈ A, ‖fderiv ℝ g (x + h (x, u x))‖ ≤ δ / (1 - (c : ℝ))) ∧
      (∀ x ∈ A, ‖fderiv ℝ (fderiv ℝ g) (x + h (x, u x))‖ ≤
        2 * δ / (1 - (c : ℝ)) ^ 3) ∧
      LipschitzOnWith c (fun x => h (x, u x)) U := by
  simpa only [div_one, one_mul] using
    exists_contDiffOn_graph_image_with_reset_at_scale (r := 1) (by norm_num)
      hU hUc hAU hu hh hv hc hδ hu1 (by simpa only [div_one] using hu2) hh1
      (by simpa only [div_one] using hh2) hv1 (by simpa only [div_one] using hv2)
