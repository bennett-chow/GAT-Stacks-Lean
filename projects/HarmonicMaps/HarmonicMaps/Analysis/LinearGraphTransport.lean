/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.LocalGraphTransform

/-!
# Local graph transport with different horizontal spaces

A fixed continuous linear equivalence identifies the old and new base spaces.
The output graph is defined over the actual horizontal image in the new space,
with derivative estimates in that space's own norm. This is the analytic bridge
for regraphing between nearby planes.
-/
open Set ContinuousLinearMap
open scoped NNReal
noncomputable section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- First-order graph transport between different horizontal spaces retains
one graph on its exact open horizontal image. A second-derivative hypothesis
upgrades that same graph, without a second inverse construction. -/
theorem exists_contDiffOn_graph_with_fderiv_bound_of_linearEquiv
    (e : E ≃L[ℝ] G) {f : E → G × F} {s : Set E} {c : ℝ≥0}
    {n : WithTop ℕ∞} (hs : IsOpen s) (hf : ContDiffOn ℝ n f s) (hn : 1 ≤ n)
    (hh : LipschitzOnWith c (fun x => e.symm (f x).1 - x) s) (hc : c < 1) :
    let K : ℝ≥0 := (1 - c)⁻¹ * ‖(e.symm : G →L[ℝ] E)‖₊
    ∃ g : G → F, ContDiffOn ℝ n g ((fun x => (f x).1) '' s) ∧
      f '' s = ((fun x => (f x).1) '' s).graphOn g ∧
      (∀ x ∈ s, g (f x).1 = (f x).2) ∧
      (∀ x ∈ s, ‖fderiv ℝ g (f x).1‖ ≤ ‖fderiv ℝ (fun y => (f y).2) x‖ * K) ∧
      InjOn f s ∧ IsOpen ((fun x => (f x).1) '' s) ∧
      (ContDiffOn ℝ 2 f s →
        ContDiffOn ℝ 2 g ((fun x => (f x).1) '' s) ∧
          ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ g) (f x).1‖ ≤
            ‖fderiv ℝ (fun y => (f y).2) x‖ *
              ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ * (K : ℝ) ^ 3 +
            ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ * (K : ℝ) ^ 2) := by
  let f₀ : E → E × F := fun x => (e.symm (f x).1, (f x).2)
  have hf₀ : ContDiffOn ℝ n f₀ s :=
    (e.symm.contDiff.comp_contDiffOn hf.fst).prodMk hf.snd
  obtain ⟨j, _hj, _hjs, hjtarget, _hji, _hjci, hg₀, _himage₀, hparam₀,
      _hgd₀, hd₀, hinj₀, hupgrade₀⟩ :=
    exists_contDiffOn_graph_with_horizontal_inverse hs hf₀ hn hh hc
  let g₀ : E → F := fun y => (f₀ (j.symm y)).2
  have hopen : IsOpen ((fun x => e.symm (f x).1) '' s) := hjtarget ▸ j.open_target
  let g : G → F := g₀ ∘ e.symm
  have hmaps : MapsTo e.symm ((fun x => (f x).1) '' s)
      ((fun x => e.symm (f x).1) '' s) := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  have hga (x : E) (hx : x ∈ s) : ContDiffAt ℝ n g₀ (e.symm (f x).1) :=
    hg₀.contDiffAt (hopen.mem_nhds ⟨x, hx, rfl⟩)
  have hn0 : n ≠ 0 := by intro h; subst n; norm_num at hn
  have hparam (x : E) (hx : x ∈ s) : g (f x).1 = (f x).2 := hparam₀ x hx
  have heD (y : G) : fderiv ℝ e.symm y = (e.symm : G →L[ℝ] E) :=
    e.symm.toContinuousLinearMap.fderiv
  refine ⟨g, hg₀.comp e.symm.contDiff.contDiffOn hmaps, ?_, hparam, ?_, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_graphOn]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hparam x hx⟩
    · rintro ⟨⟨x, hx, hxy⟩, hz⟩
      change (f x).1 = z.1 at hxy
      refine ⟨x, hx, Prod.ext hxy ?_⟩
      rw [← hparam x hx, hxy]
      exact hz
  · intro x hx
    change ‖fderiv ℝ (g₀ ∘ e.symm) (f x).1‖ ≤ _
    rw [fderiv_comp _ ((hga x hx).differentiableAt hn0) e.symm.differentiableAt, heD]
    apply (opNorm_comp_le _ _).trans
    have h := mul_le_mul_of_nonneg_right (hd₀ x hx) (norm_nonneg (e.symm : G →L[ℝ] E))
    simpa only [f₀, NNReal.coe_mul, coe_nnnorm, mul_assoc] using h
  · intro x hx y hy hxy
    apply hinj₀ hx hy
    simp only [f₀, hxy]
  · have himage : (fun x => (f x).1) '' s =
        e '' ((fun x => e.symm (f x).1) '' s) := by
      rw [Set.image_image]
      simp only [e.apply_symm_apply]
    rw [himage]
    exact e.isOpenMap _ hopen
  · intro hf₂
    have hf₀₂ : ContDiffOn ℝ 2 f₀ s :=
      (e.symm.contDiff.comp_contDiffOn hf₂.fst).prodMk hf₂.snd
    obtain ⟨hg₀₂, hdd₀⟩ := hupgrade₀ hf₀₂
    have hga₂ (x : E) (hx : x ∈ s) : ContDiffAt ℝ 2 g₀ (e.symm (f x).1) :=
      hg₀₂.contDiffAt (hopen.mem_nhds ⟨x, hx, rfl⟩)
    have heDD (y : G) : fderiv ℝ (fderiv ℝ e.symm) y = 0 := by
      rw [funext heD, fderiv_const_apply]
    refine ⟨hg₀₂.comp e.symm.contDiff.contDiffOn hmaps, ?_⟩
    intro x hx
    have h := e.symm.contDiff.contDiffAt.norm_fderiv_fderiv_comp_le (hga₂ x hx)
    rw [heD, heDD, ContinuousLinearMap.opNorm_zero, mul_zero, zero_add] at h
    apply h.trans
    have hH := (hf₂.fst.contDiffAt (hs.mem_nhds hx)).norm_fderiv_fderiv_clm_comp_le
      (e.symm : G →L[ℝ] E)
    calc
      _ ≤ (‖fderiv ℝ (fun y => (f y).2) x‖ *
          (‖(e.symm : G →L[ℝ] E)‖ * ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖) *
          (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 3 +
          ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ * (((1 - c)⁻¹ : ℝ≥0) : ℝ) ^ 2) *
          ‖(e.symm : G →L[ℝ] E)‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply (hdd₀ x hx).trans
        gcongr
        simpa only [f₀, Function.comp_def, ContinuousLinearEquiv.coe_coe] using hH
      _ = _ := by simp only [NNReal.coe_mul, coe_nnnorm]; ring

/-- Graph transport between different horizontal spaces, with the complete
inverse norm charged in the first and second derivative estimates. -/
theorem exists_contDiffOn_graph_with_derivative_bounds_of_linearEquiv
    (e : E ≃L[ℝ] G) {f : E → G × F} {s : Set E} {c : ℝ≥0}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s)
    (hh : LipschitzOnWith c (fun x => e.symm (f x).1 - x) s) (hc : c < 1) :
    let K : ℝ≥0 := (1 - c)⁻¹ * ‖(e.symm : G →L[ℝ] E)‖₊
    ∃ g : G → F, ContDiffOn ℝ 2 g ((fun x => (f x).1) '' s) ∧
      f '' s = ((fun x => (f x).1) '' s).graphOn g ∧
      (∀ x ∈ s, g (f x).1 = (f x).2) ∧
      (∀ x ∈ s, ‖fderiv ℝ g (f x).1‖ ≤ ‖fderiv ℝ (fun y => (f y).2) x‖ * K) ∧
      (∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ g) (f x).1‖ ≤
        ‖fderiv ℝ (fun y => (f y).2) x‖ *
          ‖fderiv ℝ (fderiv ℝ (fun y => (f y).1)) x‖ * (K : ℝ) ^ 3 +
        ‖fderiv ℝ (fderiv ℝ (fun y => (f y).2)) x‖ * (K : ℝ) ^ 2) ∧
      InjOn f s := by
  obtain ⟨g, hg, himage, hparam, hd, hinj, _hopen, hupgrade⟩ :=
    exists_contDiffOn_graph_with_fderiv_bound_of_linearEquiv e hs hf (by norm_num) hh hc
  exact ⟨g, hg, himage, hparam, hd, (hupgrade hf).2, hinj⟩

/-- Changing the linear base charges its inverse norm against the available
horizontal-image radius. This also handles zero-dimensional spaces. -/
theorem LipschitzOnWith.closedBall_subset_image_of_linearEquiv_sub
    (e : E ≃L[ℝ] G) {H : E → G} {U : Set E} {c : ℝ≥0}
    (hh : LipschitzOnWith c (fun x => e.symm (H x) - x) U)
    {a : E} {r s : ℝ} (hr : 0 ≤ r) (hball : Metric.closedBall a r ⊆ U)
    (hs : ‖(e.symm : G →L[ℝ] E)‖ * s ≤ (1 - (c : ℝ)) * r) :
    Metric.closedBall (H a) s ⊆ H '' U := by
  intro y hy
  have hy' : e.symm y ∈ Metric.closedBall (e.symm (H a)) ((1 - (c : ℝ)) * r) := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
    apply (le_opNorm (e.symm : G →L[ℝ] E) (y - H a)).trans
    apply le_trans _ hs
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy) (norm_nonneg _)
  obtain ⟨x, hx, hxy⟩ := hh.closedBall_subset_image_of_sub_id hr hball hy'
  exact ⟨x, hx, e.symm.injective hxy⟩
