/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

/-!
# Similarities preserve quantitative full-disk normal graphs

Both the full graph
inclusion and the exact clipped-image identity are transported, with the same
scaled graph witness carrying the complete normalized C² estimate.
No truncation of the ambient surface is made here.
-/

open Set Metric
noncomputable section

private theorem graph_rescaling_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) {s : ℝ} (hs : s ≠ 0) :
    fderiv ℝ (fun v => s • g (s⁻¹ • v)) =
      fun v => fderiv ℝ g (s⁻¹ • v) := by
  change fderiv ℝ (s • (fun v => g (s⁻¹ • v))) = _
  rw [fderiv_const_smul_field]
  funext v
  simp only [Pi.smul_apply, fderiv_comp_smul, smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem graph_rescaling_second_fderiv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) {s : ℝ} (hs : s ≠ 0) (v : E) :
    fderiv ℝ (fderiv ℝ (fun w => s • g (s⁻¹ • w))) v =
      s⁻¹ • fderiv ℝ (fderiv ℝ g) (s⁻¹ • v) := by
  rw [graph_rescaling_fderiv g hs]
  exact fderiv_comp_smul _

private theorem graph_rescaling_jet
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) {s : ℝ} (hs : 0 < s) (r : ℝ) (v : E) :
    ‖s • g (s⁻¹ • v)‖ + (s * r) *
        ‖fderiv ℝ (fun w => s • g (s⁻¹ • w)) v‖ +
        (s * r) ^ 2 * ‖fderiv ℝ (fderiv ℝ (fun w => s • g (s⁻¹ • w))) v‖ =
      s * (‖g (s⁻¹ • v)‖ + r * ‖fderiv ℝ g (s⁻¹ • v)‖ +
        r ^ 2 * ‖fderiv ℝ (fderiv ℝ g) (s⁻¹ • v)‖) := by
  have hfirst := congrFun (graph_rescaling_fderiv g hs.ne') v
  have hsecond := graph_rescaling_second_fderiv g hs.ne' v
  have hn : ‖s⁻¹ • fderiv ℝ (fderiv ℝ g) (s⁻¹ • v)‖ =
      s⁻¹ * ‖fderiv ℝ (fderiv ℝ g) (s⁻¹ • v)‖ :=
    norm_smul_of_nonneg (inv_nonneg.mpr hs.le) (fderiv ℝ (fderiv ℝ g) (s⁻¹ • v))
  rw [hfirst, hsecond, norm_smul_of_nonneg hs.le, hn]
  field_simp

private theorem mem_ball_inv_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s r : ℝ} (hs : 0 < s) (v : E) :
    s⁻¹ • v ∈ ball (0 : E) r ↔ v ∈ ball (0 : E) (s * r) := by
  simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs)]
  rw [← div_eq_inv_mul, div_lt_iff₀ hs]
  rw [mul_comm r s]

private theorem similarity_mem_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s r : ℝ} (hs : 0 < s) (a x y : E) :
    a + s • y ∈ ball (a + s • x) (s * r) ↔ y ∈ ball x r := by
  simp only [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_lt_mul_iff_right₀ hs]

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local instance graphSimilarityNormedSpace (P : Submodule ℝ E) : NormedSpace ℝ P :=
  P.normedSpace

/-- Translation and positive dilation preserve the full-disk normal-graph
condition, including exact ambient clipping and the summed normalized jet bound.
The ambient set may be unbounded; no boundary truncation is inferred. -/
theorem exists_normalGraph_on_similarity
    (P : Submodule ℝ E) {K : Set E} (a x q : E) {s r δ : ℝ}
    (hs : 0 < s)
    (g : P → Pᗮ) (hg : ContDiffOn ℝ 2 g (ball 0 r))
    (hin : (fun v : P => q + (v : E) + (g v : E)) '' ball 0 r ⊆ K)
    (heq : K ∩ ball x r =
      (fun v : P => q + (v : E) + (g v : E)) '' ball 0 r ∩ ball x r)
    (hoff : dist q x ≤ δ * r)
    (hjet : ∀ v ∈ ball (0 : P) r,
      ‖g v‖ + r * ‖fderiv ℝ g v‖ + r ^ 2 * ‖fderiv ℝ (fderiv ℝ g) v‖ ≤ δ * r) :
    ∃ G : P → Pᗮ, ContDiffOn ℝ 2 G (ball 0 (s * r)) ∧
      (fun v : P => (a + s • q) + (v : E) + (G v : E)) '' ball 0 (s * r) ⊆
        (fun y => a + s • y) '' K ∧
      ((fun y => a + s • y) '' K) ∩ ball (a + s • x) (s * r) =
        (fun v : P => (a + s • q) + (v : E) + (G v : E)) ''
          ball 0 (s * r) ∩ ball (a + s • x) (s * r) ∧
      dist (a + s • q) (a + s • x) ≤ δ * (s * r) ∧
      ∀ v ∈ ball (0 : P) (s * r),
        ‖G v‖ + (s * r) * ‖fderiv ℝ G v‖ +
          (s * r) ^ 2 * ‖fderiv ℝ (fderiv ℝ G) v‖ ≤ δ * (s * r) := by
  let G : P → Pᗮ := fun v => s • g (s⁻¹ • v)
  have hmap : MapsTo (fun v : P => s⁻¹ • v) (ball 0 (s * r)) (ball 0 r) :=
    fun v hv => (mem_ball_inv_smul hs v).mpr hv
  have hG : ContDiffOn ℝ 2 G (ball 0 (s * r)) :=
    (hg.comp (contDiff_id.const_smul s⁻¹).contDiffOn hmap).const_smul s
  have hid (v : P) :
      (a + s • q) + (v : E) + (G v : E) =
        a + s • (q + ((s⁻¹ • v : P) : E) + (g (s⁻¹ • v) : E)) := by
    simp only [G, Submodule.coe_smul, smul_add, smul_smul,
      mul_inv_cancel₀ hs.ne', one_smul]
    abel
  have hfull :
      (fun v : P => (a + s • q) + (v : E) + (G v : E)) '' ball 0 (s * r) =
        (fun y => a + s • y) ''
          ((fun v : P => q + (v : E) + (g v : E)) '' ball 0 r) := by
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, ⟨s⁻¹ • v, hmap hv, rfl⟩, (hid v).symm⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨s • v, ?_, ?_⟩
      · apply (mem_ball_inv_smul hs (s • v)).mp
        simpa only [inv_smul_smul₀ hs.ne'] using hv
      · dsimp only
        rw [hid]
        simp only [inv_smul_smul₀ hs.ne']
  refine ⟨G, hG, ?_, ?_, ?_, ?_⟩
  · rw [hfull]
    exact image_mono hin
  · rw [hfull]
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hb⟩
      have hzball := (similarity_mem_ball hs a x z).mp hb
      have hzboth : z ∈ K ∩ ball x r := ⟨hz, hzball⟩
      rw [heq] at hzboth
      exact ⟨⟨z, hzboth.1, rfl⟩, hb⟩
    · rintro ⟨⟨z, hz, rfl⟩, hb⟩
      exact ⟨⟨z, hin hz, rfl⟩, hb⟩
  · have hh := mul_le_mul_of_nonneg_left hoff hs.le
    simpa only [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hs, mul_left_comm s δ r] using hh
  · intro v hv
    change ‖s • g (s⁻¹ • v)‖ + (s * r) *
        ‖fderiv ℝ (fun w => s • g (s⁻¹ • w)) v‖ +
        (s * r) ^ 2 * ‖fderiv ℝ (fderiv ℝ (fun w => s • g (s⁻¹ • w))) v‖ ≤ _
    rw [graph_rescaling_jet g hs r v]
    simpa only [mul_left_comm s δ r] using
      mul_le_mul_of_nonneg_left (hjet (s⁻¹ • v) (hmap hv)) hs.le

end Submodule
